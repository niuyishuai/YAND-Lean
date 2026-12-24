import YAND.Core.LineSearch
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A descent estimate obtained by integrating the first-order remainder. -/
namespace YAND
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem fderiv_quadratic_upper_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {l : NNReal}
    (hd : ∀ x, HasFDerivAt f (f' x) x) (hl : LipschitzWith l f') (x y : E) :
    f y ≤ f x + f' x (y - x) + (l : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x
  let r : ℝ → ℝ := fun t => f (x + t • d) - f x - t * f' x d
  let v : ℝ → ℝ := fun t => (f' (x + t • d) - f' x) d
  have hr (t : ℝ) : HasDerivAt r (v t) t := by
    have hpath : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    convert!
      (((hd _).comp_hasDerivAt t hpath).sub_const (f x)).sub
        ((hasDerivAt_id t).mul_const (f' x d)) using 1
    simp [v]
  have hv : Continuous v := by
    exact ((hl.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).clm_apply continuous_const
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      v t ≤ ((l : ℝ) * ‖d‖ ^ 2) * t := by
    calc
      v t ≤ ‖v t‖ := le_abs_self _
      _ ≤ ‖f' (x + t • d) - f' x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((l : ℝ) * ‖(x + t • d) - x‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (hl.norm_sub_le _ _) (norm_nonneg _)
      _ = _ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hr t) (hv.intervalIntegrable 0 1)
  have hcomp := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
    zero_le_one (hv.intervalIntegrable 0 1)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hb
  change (∫ u in (0 : ℝ)..1, v u) ≤ ∫ u in (0 : ℝ)..1, (l : ℝ) * ‖d‖ ^ 2 * u at hcomp
  rw [hint, intervalIntegral.integral_const_mul, integral_id] at hcomp
  simp [r, d] at hcomp
  simp only [map_sub]
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L : NNReal}

/-- The descent lemma for the project's genuine gradient field. -/
theorem HasGradientFieldOn.quadratic_upper_bound
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g) (x y : E) :
    f y ≤ f x + inner (𝕜 := ℝ) (g x) (y - x) + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  have hder : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z := fun z => hf z (Set.mem_univ z)
  have hlip : LipschitzWith L (fun z => innerSL ℝ (g z)) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [← map_sub, innerSL_apply_norm]
    exact hLip.norm_sub_le x y
  exact fderiv_quadratic_upper_bound hder hlip x y

/-- The descent lemma along any ray, without a normalization assumption. -/
theorem HasGradientFieldOn.ray_quadratic_upper_bound
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g) (x d : E) (a : ℝ) :
    f (x + a • d) ≤ f x + a * inner (𝕜 := ℝ) (g x) d +
      (L : ℝ) / 2 * a ^ 2 * ‖d‖ ^ 2 := by
  have h := hf.quadratic_upper_bound hLip x (x + a • d)
  simpa only [add_sub_cancel_left, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using h

end YAND



