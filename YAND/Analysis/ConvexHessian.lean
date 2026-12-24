import YAND.Convergence.StrongConvex
import YAND.Analysis.HessianOperator

open Set InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem HasGradientFieldOn.strong_monotone {f : E → ℝ} {g : E → E} {mu : ℝ}
    (hf : HasGradientFieldOn f g univ) (hc : StrongConvexOn univ mu f) (x y : E) :
    mu * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  have hxy := hf.strong_convex_lower hc x y
  have hyx := hf.strong_convex_lower hc y x
  have he : x - y = -(y - x) := by abel
  rw [he, inner_neg_right, norm_neg] at hyx
  rw [inner_sub_left]
  nlinarith

theorem strongConvex_hessian_lower {f : E → ℝ} {mu : ℝ}
    (hf : ∀ x, ContDiffAt ℝ 2 f x) (hc : StrongConvexOn univ mu f) (x u : E) :
    mu * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u := by
  have hgf : HasGradientFieldOn f (gradient f) univ := fun y _ =>
    gradient_hasFDerivAt ((hf y).differentiableAt (by norm_num))
  let K := mu * ‖u‖ ^ 2
  let F := fun t : ℝ => ⟪gradient f (x + t • u), u⟫_ℝ - t * K
  have hmono : Monotone F := by
    intro a b hab
    rcases hab.eq_or_lt with he | hab
    · subst b; rfl
    have hh := hgf.strong_monotone hc (x + a • u) (x + b • u)
    have he : (x + b • u) - (x + a • u) = (b - a) • u := by module
    rw [he, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left] at hh
    have hh' : (b - a) ^ 2 * K ≤ (b - a) *
        (⟪gradient f (x + b • u), u⟫_ℝ - ⟪gradient f (x + a • u), u⟫_ℝ) := by
      convert hh using 1
      dsimp [K]
      ring
    dsimp [F]
    by_contra hn
    have hneg : ⟪gradient f (x + b • u), u⟫_ℝ - ⟪gradient f (x + a • u), u⟫_ℝ - (b - a) * K < 0 := by linarith
    have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hab) hneg
    nlinarith
  have hpath : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have hgrad : HasFDerivAt (gradient f) (hessianOperator f x) (x + (0 : ℝ) • u) := by
    simpa using gradient_hasFDerivAt_hessian (hf x)
  have hdgrad := hgrad.comp_hasDerivAt 0 hpath
  have hd : HasDerivAt F (⟪hessianOperator f x u, u⟫_ℝ - K) 0 := by
    convert! (hdgrad.inner ℝ (hasDerivAt_const (0 : ℝ) u)).sub ((hasDerivAt_id' (0 : ℝ)).mul_const K) using 1
    simp
  have hh := hd.nonneg_of_monotone hmono
  rw [hessianOperator_inner] at hh
  change 0 ≤ fderiv ℝ (fderiv ℝ f) x u u - mu * ‖u‖ ^ 2 at hh
  linarith

theorem smooth_hessian_norm_le {f : E → ℝ} {L : NNReal} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hL : LipschitzWith L (gradient f)) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L := by
  rw [← hessianOperator_norm]
  exact (gradient_hasFDerivAt_hessian hf).le_of_lipschitz hL

end YAND
