import YAND.AffineGeometry.AnalyticDirectionField
import YAND.Core.Rescaling

open Module
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exactLineSearchStep_affine_iff (B : E ≃L[ℝ] E) (f : E → ℝ)
    {x d e : E} {τ : ℝ} (hτ : 0 < τ) (hd : B d = τ • e) (a : ℝ) :
    ExactLineSearchStep (f ∘ B) x d a ↔ ExactLineSearchStep f (B x) e (a * τ) := by
  have he : ExactLineSearchStep (f ∘ B) x d a ↔
      ExactLineSearchStep f (B x) (τ • e) a := by
    simp only [ExactLineSearchStep, Function.comp_apply, map_add, map_smul, hd]
  have hh := exactLineSearchStep_rescale_iff (f := f) (x := B x) (d := e) (a := a * τ) hτ
  simp only [mul_div_cancel_right₀ a hτ.ne'] at hh
  exact he.trans hh

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

/-- Section 9 exact-search run with selected positive attained ray minima. No direction bound
or strong convexity is imposed. Exact stationary stopping is extended constantly. -/
structure AnalyticExactRun (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : ℕ → E) (a : ℕ → ℝ) : Prop where
  stopped : ∀ k, g (x k) = 0 → x (k + 1) = x k
  step : ∀ k, g (x k) ≠ 0 →
    ExactLineSearchStep f (x k) (analyticDirectionField f g hdim (x k)) (a k) ∧
      x (k + 1) = x k + a k • analyticDirectionField f g hdim (x k)

theorem analyticDirectionField_covariant_exact
    (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E)
    {f : E → ℝ} {g q : E → E} {x : E}
    (hf : ContDiffAt ℝ 3 f (B x))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ)
    (hgn : g x ≠ 0) (hqn : q (B x) ≠ 0)
    (hHg : (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate)
    (hHq : (gradientTangentHessian f (B x) (q (B x))).Nondegenerate) :
    B (analyticDirectionField (f ∘ B) g hdim x) =
      (‖g x‖ / ‖q (B x)‖) • analyticDirectionField f q hdim (B x) := by
  rw [analyticDirectionField_of_ne _ _ _ _ hgn, analyticDirectionField_of_ne _ _ _ _ hqn]
  exact analyticAffineDirection_covariant_exact hdim B hf (hg x (Set.mem_univ _))
    (hq (B x) (Set.mem_univ _)) hgn hqn hHg hHq

theorem analyticExactRun_affine (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E} {x : ℕ → E} {a : ℕ → ℝ}
    (hf : ∀ k, ContDiffAt ℝ 3 f (B (x k)))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ)
    (hHg : ∀ k, g (x k) ≠ 0 → (gradientTangentHessian (f ∘ B) (x k) (g (x k))).Nondegenerate)
    (hHq : ∀ k, q (B (x k)) ≠ 0 → (gradientTangentHessian f (B (x k)) (q (B (x k)))).Nondegenerate)
    (hrun : AnalyticExactRun (f ∘ B) g hdim x a) :
    AnalyticExactRun f q hdim (B ∘ x) (fun k => a k * (‖g (x k)‖ / ‖q (B (x k))‖)) := by
  constructor
  · intro k hk
    exact congrArg B (hrun.stopped k ((gradient_comp_zero_iff B hg hq (x k)).mpr hk))
  · intro k hqn
    have hgn : g (x k) ≠ 0 := mt (gradient_comp_zero_iff B hg hq (x k)).mp hqn
    have hd := analyticDirectionField_covariant_exact hdim B (hf k) hg hq hgn hqn (hHg k hgn) (hHq k hqn)
    obtain ⟨ha, hx⟩ := hrun.step k hgn
    refine ⟨(exactLineSearchStep_affine_iff B f (div_pos (norm_pos_iff.mpr hgn)
      (norm_pos_iff.mpr hqn)) hd (a k)).mp ha, ?_⟩
    change B (x (k + 1)) = _
    rw [hx, affine_search_step B hd]
    rfl

/-- Coupled choices suffice for independent runs; no uniqueness is assumed here. -/
theorem analyticExactRun_correspond_of_coupled
    (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E)
    {f : E → ℝ} {g q : E → E} {x y : ℕ → E} {a b : ℕ → ℝ}
    (hf : ∀ k, ContDiffAt ℝ 3 f (B (x k)))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ) (hq : HasGradientFieldOn f q Set.univ)
    (hHg : ∀ k, g (x k) ≠ 0 → (gradientTangentHessian (f ∘ B) (x k) (g (x k))).Nondegenerate)
    (hHq : ∀ k, q (B (x k)) ≠ 0 → (gradientTangentHessian f (B (x k)) (q (B (x k)))).Nondegenerate)
    (hx : AnalyticExactRun (f ∘ B) g hdim x a) (hy : AnalyticExactRun f q hdim y b)
    (h0 : y 0 = B (x 0))
    (hc : ∀ k, y k = B (x k) → g (x k) ≠ 0 → b k = a k * (‖g (x k)‖ / ‖q (B (x k))‖)) :
    ∀ k, y k = B (x k) := by
  have hm := analyticExactRun_affine hdim B hf hg hq hHg hHq hx
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    by_cases hz : g (x k) = 0
    · have hqz : q (y k) = 0 := by rw [ih]; exact (gradient_comp_zero_iff B hg hq (x k)).mp hz
      rw [hy.stopped k hqz, hx.stopped k hz, ih]
    · have hqn : q (B (x k)) ≠ 0 := mt (gradient_comp_zero_iff B hg hq (x k)).mpr hz
      have hqy : q (y k) ≠ 0 := by rwa [ih]
      rw [(hy.step k hqy).2, ih, hc k ih hz]
      exact (hm.step k hqn).2.symm

/-- Unique ray minima imply the needed coupling, hence corresponding independent runs. -/
theorem analyticExactRun_correspond_of_unique
    (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E)
    {f : E → ℝ} {g q : E → E} {x y : ℕ → E} {a b : ℕ → ℝ}
    (hf : ∀ k, ContDiffAt ℝ 3 f (B (x k)))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ) (hq : HasGradientFieldOn f q Set.univ)
    (hHg : ∀ k, g (x k) ≠ 0 → (gradientTangentHessian (f ∘ B) (x k) (g (x k))).Nondegenerate)
    (hHq : ∀ k, q (B (x k)) ≠ 0 → (gradientTangentHessian f (B (x k)) (q (B (x k)))).Nondegenerate)
    (hx : AnalyticExactRun (f ∘ B) g hdim x a) (hy : AnalyticExactRun f q hdim y b)
    (h0 : y 0 = B (x 0))
    (hu : ∀ k u v, ExactLineSearchStep f (B (x k)) (analyticDirectionField f q hdim (B (x k))) u →
      ExactLineSearchStep f (B (x k)) (analyticDirectionField f q hdim (B (x k))) v → u = v) :
    ∀ k, y k = B (x k) := by
  apply analyticExactRun_correspond_of_coupled hdim B hf hg hq hHg hHq hx hy h0
  intro k ih hgn
  have hqn : q (B (x k)) ≠ 0 := mt (gradient_comp_zero_iff B hg hq (x k)).mpr hgn
  have hqy : q (y k) ≠ 0 := by rwa [ih]
  have hb := (hy.step k hqy).1
  rw [ih] at hb
  exact hu k _ _ hb ((analyticExactRun_affine hdim B hf hg hq hHg hHq hx).step k hqn).1

end YAND
