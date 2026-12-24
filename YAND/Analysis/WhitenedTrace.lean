import YAND.Analysis.TraceContraction
import YAND.Analysis.HessianNormalization
import Mathlib.Tactic.Linarith

noncomputable section
open Module InnerProductSpace
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

omit [FiniteDimensional ℝ E] in
/-- Quadratic normalization determines the full symmetric bilinear form. -/
theorem normalizedOperator_inner (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric)
    (A : E ≃L[ℝ] E) (hA : ∀ x : E, ⟪H (A x), A x⟫_ℝ = ‖x‖ ^ 2) (x y : E) :
    ⟪H (A x), A y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hh := hA (x + y)
  have hs : ⟪H (A y), A x⟫_ℝ = ⟪H (A x), A y⟫_ℝ := by
    have h := hH (A y) (A x)
    change ⟪H (A y), A x⟫_ℝ = ⟪A y, H (A x)⟫_ℝ at h
    exact h.trans (real_inner_comm _ _)
  simp only [map_add, inner_add_left, inner_add_right, hA, hs, norm_add_sq_real] at hh
  nlinarith

omit [FiniteDimensional ℝ E] in
/-- The inverse-Hessian trace equals contraction along any actual normalized basis. -/
theorem normalizedOperator_trace (Q A : E ≃L[ℝ] E)
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    LinearMap.trace ℝ E (Q.symm.toContinuousLinearMap.comp T).toLinearMap =
      ∑ i, ⟪T (A (b i)), A (b i)⟫_ℝ := by
  rw [← LinearMap.trace_conj' (Q.symm.toContinuousLinearMap.comp T).toLinearMap
    A.symm.toLinearEquiv, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i, A.symm (Q.symm (T (A (b i))))⟫_ℝ = _
  rw [real_inner_comm (A.symm (Q.symm (T (A (b i))))) (b i), ← hA]
  simp

/-- The normalized cubic vector is the inverse Hessian applied to its true trace covector. -/
theorem normalizedCubicContraction (Q A : E ≃L[ℝ] E)
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    A (∑ i, (∑ j, B (A (b i)) (A (b j)) (A (b j))) • b i) =
      Q.symm ((toDual ℝ E).symm
        (operatorTraceContraction b Q.symm.toContinuousLinearMap
          ((toDual ℝ E).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp B))) := by
  apply Q.injective
  rw [Q.apply_symm_apply]
  apply ext_inner_right ℝ
  intro u
  rw [toDual_symm_apply, operatorTraceContraction_apply]
  rw [normalizedOperator_trace Q A hA b]
  change ⟪Q (A _), u⟫_ℝ =
    ∑ i, ⟪(toDual ℝ E).symm (B u (A (b i))), A (b i)⟫_ℝ
  simp only [toDual_symm_apply]
  have hmetric := hA
    (∑ i, (∑ j, B (A (b i)) (A (b j)) (A (b j))) • b i) (A.symm u)
  rw [A.apply_symm_apply] at hmetric
  rw [hmetric, sum_inner]
  simp only [real_inner_smul_left]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hu : u = ∑ i, ⟪b i, A.symm u⟫_ℝ • A (b i) := by
    calc
      u = A (A.symm u) := (A.apply_symm_apply u).symm
      _ = A (∑ i, ⟪b i, A.symm u⟫_ℝ • b i) := congrArg A (b.sum_repr' (A.symm u)).symm
      _ = _ := by simp only [map_sum, map_smul]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end YAND
