import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Module
open scoped InnerProductSpace
namespace YAND
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem abs_operator_trace_le (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Fintype.card ι * ‖T‖ := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap b]
  calc
    _ ≤ ∑ i, |⟪b i, T (b i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖T‖ := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ‖b i‖ * ‖T (b i)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖b i‖ * (‖T‖ * ‖b i‖) := mul_le_mul_of_nonneg_left
          (T.le_opNorm _) (norm_nonneg _)
        _ = ‖T‖ := by rw [b.norm_eq_one]; ring
    _ = _ := by simp

/-- A trace contraction, independent of the orthonormal basis used to build its continuous linear map. -/
noncomputable def operatorTraceContraction (b : OrthonormalBasis ι ℝ E)
    (Q : E →L[ℝ] E) (T : F →L[ℝ] E →L[ℝ] E) : F →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (b i)).comp (Q.comp (T.flip (b i)))

theorem operatorTraceContraction_apply (b : OrthonormalBasis ι ℝ E)
    (Q : E →L[ℝ] E) (T : F →L[ℝ] E →L[ℝ] E) (u : F) :
    operatorTraceContraction b Q T u = LinearMap.trace ℝ E (Q.comp (T u)).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp [operatorTraceContraction]

theorem operatorTraceContraction_independent {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (Q : E →L[ℝ] E) (T : F →L[ℝ] E →L[ℝ] E) :
    operatorTraceContraction b Q T = operatorTraceContraction c Q T := by
  ext u
  rw [operatorTraceContraction_apply, operatorTraceContraction_apply]

theorem operatorTraceContraction_norm_le (b : OrthonormalBasis ι ℝ E)
    (Q : E →L[ℝ] E) (T : F →L[ℝ] E →L[ℝ] E) :
    ‖operatorTraceContraction b Q T‖ ≤ Fintype.card ι * ‖Q‖ * ‖T‖ := by
  apply (operatorTraceContraction b Q T).opNorm_le_bound (by positivity)
  intro u
  rw [Real.norm_eq_abs, operatorTraceContraction_apply]
  calc
    _ ≤ Fintype.card ι * ‖Q.comp (T u)‖ := abs_operator_trace_le b _
    _ ≤ Fintype.card ι * (‖Q‖ * ‖T u‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
    _ ≤ Fintype.card ι * (‖Q‖ * (‖T‖ * ‖u‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

end YAND

