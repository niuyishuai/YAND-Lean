import YAND.Core.Backtracking
import YAND.AffineGeometry.Coordinates
import Mathlib.Tactic.Ring

open scoped InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Genuine gradient pairings obey the chain rule under an invertible linear map. -/
theorem gradient_pair_comp (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ) (x v : E) :
    ⟪g x, v⟫_ℝ = ⟪q (B x), B v⟫_ℝ :=
  congrArg (fun L : E →L[ℝ] ℝ => L v)
    ((hg x (Set.mem_univ _)).unique
      ((hq (B x) (Set.mem_univ _)).comp x (B : E →L[ℝ] E).hasFDerivAt))

/-- Exact stationary stopping is invariant; no norm tolerance is involved. -/
theorem gradient_comp_zero_iff (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ) (x : E) : g x = 0 ↔ q (B x) = 0 := by
  constructor
  · intro hz
    apply ext_inner_right ℝ
    intro v
    have hh := gradient_pair_comp B hg hq x (B.symm v)
    simpa only [hz, inner_zero_left, ContinuousLinearEquiv.apply_symm_apply] using hh.symm
  · intro hz
    apply ext_inner_right ℝ
    intro v
    simpa only [hz, inner_zero_left] using gradient_pair_comp B hg hq x v

theorem affine_search_step (B : E ≃L[ℝ] E) {d e : E} {τ : ℝ}
    (hd : B d = τ • e) (x : E) (a : ℝ) :
    B (x + a • d) = B x + (a * τ) • e := by rw [map_add, map_smul, hd, smul_smul]

/-- A generic transport lemma; the actual affine-normal hypotheses are supplied separately. -/
theorem armijo_affine_iff (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ) {x d e : E} {τ : ℝ}
    (hτ : 0 < τ) (hd : B d = τ • e) (a c : ℝ) :
    Armijo (f ∘ B) g x d a c ↔ Armijo f q (B x) e (a * τ) c := by
  have hs : ⟪g x, d⟫_ℝ = τ * ⟪q (B x), e⟫_ℝ := by
    rw [gradient_pair_comp B hg hq x d, hd, inner_smul_right]
  have ht : c * a * (τ * ⟪q (B x), e⟫_ℝ) = c * (a * τ) * ⟪q (B x), e⟫_ℝ := by ring
  simp only [Armijo, Function.comp_apply, affine_search_step B hd, hs, ht,
    mul_pos_iff_of_pos_right hτ]

theorem strongWolfe_affine_iff (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ) {x d e : E} {τ : ℝ}
    (hτ : 0 < τ) (hd : B d = τ • e) (a c₁ c₂ : ℝ) :
    StrongWolfe (f ∘ B) g x d a c₁ c₂ ↔
      StrongWolfe f q (B x) e (a * τ) c₁ c₂ := by
  have hs (w : E) : ⟪g w, d⟫_ℝ = τ * ⟪q (B w), e⟫_ℝ := by
    rw [gradient_pair_comp B hg hq w d, hd, inner_smul_right]
  have ht : c₂ * (τ * |⟪q (B x), e⟫_ℝ|) = τ * (c₂ * |⟪q (B x), e⟫_ℝ|) := by ring
  simp only [StrongWolfe, armijo_affine_iff B hg hq hτ hd, hs, affine_search_step B hd,
    abs_mul, abs_of_pos hτ, ht, mul_le_mul_iff_right₀ hτ]

theorem backtrackingStep_scale (initial ratio τ : ℝ) (m : ℕ) :
    backtrackingStep (initial * τ) ratio m = backtrackingStep initial ratio m * τ := by
  unfold backtrackingStep
  ring

theorem firstArmijoIndex_affine_iff (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ) {x d e : E} {τ : ℝ}
    (hτ : 0 < τ) (hd : B d = τ • e) (initial ratio c : ℝ) (m : ℕ) :
    FirstArmijoIndex (f ∘ B) g x d initial ratio c m ↔
      FirstArmijoIndex f q (B x) e (initial * τ) ratio c m := by
  simp only [FirstArmijoIndex, armijo_affine_iff B hg hq hτ hd, backtrackingStep_scale]

theorem armijo_budget_failure_affine_iff (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ) {x d e : E} {τ : ℝ}
    (hτ : 0 < τ) (hd : B d = τ • e) (initial ratio c : ℝ) (N : ℕ) :
    (∀ j < N, ¬ Armijo (f ∘ B) g x d (backtrackingStep initial ratio j) c) ↔
      (∀ j < N, ¬ Armijo f q (B x) e (backtrackingStep (initial * τ) ratio j) c) := by
  simp only [armijo_affine_iff B hg hq hτ hd, backtrackingStep_scale]

end YAND
