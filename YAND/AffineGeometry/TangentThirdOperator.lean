import YAND.AffineGeometry.TangentHessianOperator
import YAND.Analysis.CoerciveOperator
import YAND.Analysis.TraceContraction

open InnerProductSpace
open scoped InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Riesz identification of the last slot of the actual cubic derivative. -/
noncomputable def thirdHessianOperator (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (toDual ℝ E).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)

theorem thirdHessianOperator_inner (f : E → ℝ) (x u v w : E) :
    ⟪thirdHessianOperator f x u v, w⟫_ℝ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w :=
  toDual_symm_apply

theorem thirdHessianOperator_norm (f : E → ℝ) (x : E) :
    ‖thirdHessianOperator f x‖ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro u
  exact (toDual ℝ E).symm.toLinearIsometry.postcomp.norm_map _

/-- All three arguments are genuinely restricted to the gradient-orthogonal tangent space. -/
noncomputable def tangentThirdOperator (f : E → ℝ) (x g : E) :
    gradientTangentSpace g →L[ℝ] gradientTangentSpace g →L[ℝ] gradientTangentSpace g :=
  let K := gradientTangentSpace g
  let R := (ContinuousLinearMap.compL ℝ K E E).flip K.subtypeL
  let L := ContinuousLinearMap.compL ℝ K E K K.orthogonalProjectionOnto
  (L.comp R).comp ((thirdHessianOperator f x).comp K.subtypeL)

theorem tangentThirdOperator_inner (f : E → ℝ) (x g : E)
    (u v w : gradientTangentSpace g) :
    ⟪tangentThirdOperator f x g u v, w⟫_ℝ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u.val v.val w.val := by
  change ⟪(gradientTangentSpace g).orthogonalProjectionOnto
    (thirdHessianOperator f x u.val v.val), w⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, thirdHessianOperator_inner]

theorem tangentThirdOperator_norm_le (f : E → ℝ) (x g : E) :
    ‖tangentThirdOperator f x g‖ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
  rw [← thirdHessianOperator_norm]
  apply (tangentThirdOperator f x g).opNorm_le_bound (M := ‖thirdHessianOperator f x‖) (norm_nonneg _)
  intro u
  apply (tangentThirdOperator f x g u).opNorm_le_bound
    (M := ‖thirdHessianOperator f x‖ * ‖u‖) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖(gradientTangentSpace g).orthogonalProjectionOnto
    (thirdHessianOperator f x u.val v.val)‖ ≤ _
  calc
    _ ≤ ‖thirdHessianOperator f x u.val v.val‖ :=
      (gradientTangentSpace g).norm_orthogonalProjectionOnto_apply_le _
    _ ≤ ‖thirdHessianOperator f x u.val‖ * ‖v.val‖ :=
      (thirdHessianOperator f x u.val).le_opNorm _
    _ ≤ (‖thirdHessianOperator f x‖ * ‖u.val‖) * ‖v.val‖ :=
      mul_le_mul_of_nonneg_right ((thirdHessianOperator f x).le_opNorm _) (norm_nonneg _)
    _ = _ := rfl

theorem tangentCubicContraction_bound {ι : Type*} [Fintype ι]
    (f : E → ℝ) (x g : E) (b : OrthonormalBasis ι ℝ (gradientTangentSpace g))
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g) {m : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ) :
    ‖operatorTraceContraction b Q.symm.toContinuousLinearMap (tangentThirdOperator f x g)‖ ≤
      (Fintype.card ι : ℝ) / m * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
  calc
    _ ≤ Fintype.card ι * ‖Q.symm.toContinuousLinearMap‖ * ‖tangentThirdOperator f x g‖ :=
      operatorTraceContraction_norm_le b _ _
    _ ≤ Fintype.card ι * m⁻¹ * ‖tangentThirdOperator f x g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (coercive_inverse_opNorm_le Q hm hQ) (by positivity)) (norm_nonneg _)
    _ ≤ Fintype.card ι * m⁻¹ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ :=
      mul_le_mul_of_nonneg_left (tangentThirdOperator_norm_le f x g) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]

end YAND

