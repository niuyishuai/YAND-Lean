import YAND.Core.Smooth
import Mathlib.Analysis.Real.Sqrt

/-!
Gradient bounds used in Theorem 7.5 of the paper.
The lower bound need not be attained. The auxiliary negative-gradient step
is used only to derive the estimate; it is not the YAND iteration.
-/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L : NNReal} {fstar : ℝ}

/-- A globally smooth objective bounded below controls the squared gradient norm. -/
theorem HasGradientFieldOn.norm_sq_le_gap
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hlower : ∀ y, fstar ≤ f y) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - fstar) := by
  have h := hf.ray_quadratic_upper_bound hLip x (-g x) ((L : ℝ)⁻¹)
  simp only [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at h
  have heq : f x + (L : ℝ)⁻¹ * -(‖g x‖ ^ 2) +
      (L : ℝ) / 2 * ((L : ℝ)⁻¹) ^ 2 * ‖g x‖ ^ 2 =
      f x - ‖g x‖ ^ 2 / (2 * (L : ℝ)) := by
    field_simp
    ring
  rw [heq] at h
  have hgap : ‖g x‖ ^ 2 / (2 * (L : ℝ)) ≤ f x - fstar := by
    linarith [hlower (x + (L : ℝ)⁻¹ • -g x)]
  have hmul := (div_le_iff₀ (show 0 < 2 * (L : ℝ) by positivity)).mp hgap
  nlinarith

/-- The uniform gradient bound on an initial sublevel set used by Armijo convergence. -/
theorem HasGradientFieldOn.norm_le_initial_gap_sqrt
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hlower : ∀ y, fstar ≤ f y)
    (x x0 : E) (hsub : f x ≤ f x0) :
    ‖g x‖ ≤ Real.sqrt (2 * (L : ℝ) * (f x0 - fstar)) := by
  apply Real.le_sqrt_of_sq_le
  exact (hf.norm_sq_le_gap hLip hL hlower x).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hsub fstar) (by positivity))

/-- A point attaining the global lower bound is stationary, without convexity. -/
theorem HasGradientFieldOn.eq_zero_of_eq_lower_bound
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hlower : ∀ y, fstar ≤ f y)
    (x : E) (hx : f x = fstar) : g x = 0 := by
  have h := hf.norm_sq_le_gap hLip hL hlower x
  rw [hx, sub_self, mul_zero] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (g x)]

end YAND
