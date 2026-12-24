import YAND.Analysis.OperatorMatrix
import YAND.AffineGeometry.TangentThirdOperator
import YAND.AffineGeometry.HigherNormalCoordinates

open Module Matrix InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem tangentThirdOperator_matrix {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 3 f x) (k : ι) :
    LinearMap.toMatrix (normalTangentOrthonormalBasis hg hb).toBasis
      (normalTangentOrthonormalBasis hg hb).toBasis
      (tangentThirdOperator f x g (normalTangentOrthonormalBasis hg hb k)).toLinearMap =
      (levelTangentThird (normalCoordinateFunction b f x) 0 k)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]
  change ⟪normalTangentOrthonormalBasis hg hb i,
    tangentThirdOperator f x g (normalTangentOrthonormalBasis hg hb k)
      (normalTangentOrthonormalBasis hg hb j)⟫_ℝ = _
  rw [real_inner_comm, tangentThirdOperator_inner]
  simp only [normalTangentOrthonormalBasis_apply]
  exact (normalCoordinateFunction_thirdFDeriv hf _ _ _).symm

theorem tangentInverse_matrix {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 2 f x)
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g) :
    LinearMap.toMatrix (normalTangentOrthonormalBasis hg hb).toBasis
      (normalTangentOrthonormalBasis hg hb).toBasis Q.symm.toLinearMap =
      (levelTangentHessian (normalCoordinateFunction b f x) 0)⁻¹ := by
  rw [continuousLinearEquiv_inverse_matrix]
  have he : Q.toLinearMap = (tangentHessianOperator f x g).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hQ
  rw [he, tangentHessianOperator_matrix hg hb hf]

theorem tangentCubicContraction_coordinates {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 3 f x)
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g) (k : ι) :
    operatorTraceContraction (normalTangentOrthonormalBasis hg hb)
      Q.symm.toContinuousLinearMap (tangentThirdOperator f x g)
      (normalTangentOrthonormalBasis hg hb k) =
    trace ((levelTangentHessian (normalCoordinateFunction b f x) 0)⁻¹ *
      levelTangentThird (normalCoordinateFunction b f x) 0 k) := by
  rw [operatorTraceContraction_apply, LinearMap.trace_eq_matrix_trace ℝ
    (normalTangentOrthonormalBasis hg hb).toBasis]
  change trace (LinearMap.toMatrix _ _ (Q.symm.toLinearMap.comp
    (tangentThirdOperator f x g (normalTangentOrthonormalBasis hg hb k)).toLinearMap)) = _
  rw [LinearMap.toMatrix_comp _ (normalTangentOrthonormalBasis hg hb).toBasis,
    tangentInverse_matrix hg hb (hf.of_le (by norm_num)) Q hQ,
    tangentThirdOperator_matrix hg hb hf]
  have hs := (levelTangentHessian_symmetric
    ((normalCoordinateFunction_contDiffAt (b := b) hf).of_le (by norm_num))).inv
  rw [← trace_transpose, transpose_mul, transpose_transpose, hs.eq, trace_mul_comm]

end YAND
