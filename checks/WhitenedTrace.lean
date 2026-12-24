import YAND
noncomputable section
open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace WhitenedTraceValidation
open YAND

/-- An orientation-reversing normalization and nonzero cubic retain the exact fourth scale factor. -/
theorem reflectedScalar :
    let Q : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 4 : ℝ) (by norm_num))
    let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.mul ℝ ℝ)
    Q.symm ((toDual ℝ ℝ).symm (operatorTraceContraction (OrthonormalBasis.singleton Unit ℝ)
      Q.symm.toContinuousLinearMap
      ((toDual ℝ ℝ).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp B))) = 16 := by
  dsimp only
  let Q : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 4 : ℝ) (by norm_num))
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (-2 : ℝ) (by norm_num))
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.mul ℝ ℝ)
  have hA (x y : ℝ) : ⟪Q (A x), A y⟫_ℝ = ⟪x, y⟫_ℝ := by
    change ⟪(1 / 4 : ℝ) • ((-2 : ℝ) • x), (-2 : ℝ) • y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_left, inner_smul_right]
    ring
  have he := normalizedCubicContraction Q A hA (OrthonormalBasis.singleton Unit ℝ) B
  convert he.symm using 1
  norm_num [A, B, ContinuousLinearEquiv.smulLeft, OrthonormalBasis.singleton_apply]


end WhitenedTraceValidation
#print axioms WhitenedTraceValidation.reflectedScalar
