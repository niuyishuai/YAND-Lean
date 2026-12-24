import YAND

namespace CoordinateValidation

theorem coordinateTransfer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    YAND.Paper.CoordinateRateTransferClaim E :=
  YAND.Paper.coordinate_rate_transfer E

/-- The public constant really is Mathlib's last finite-dimensional singular value. -/
theorem standardMinimum (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (B : E ≃L[ℝ] E) :
    (B : E →L[ℝ] E).toLinearMap.singularValues (Module.finrank ℝ E - 1) =
      1 / ‖(B.symm : E →L[ℝ] E)‖ :=
  YAND.leastSingularValue_eq_inv_norm B

theorem identityMinimum : YAND.leastSingularValue (ContinuousLinearEquiv.refl ℝ ℝ) = 1 := by
  rw [YAND.leastSingularValue_eq_inv_norm]
  change 1 / ‖ContinuousLinearMap.id ℝ ℝ‖ = 1
  simp

noncomputable def doubling : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 (2 : ℝ) (by norm_num))

theorem doublingNorms : ‖(doubling : ℝ →L[ℝ] ℝ)‖ = 2 ∧
    ‖(doubling.symm : ℝ →L[ℝ] ℝ)‖ = 1/2 := by
  have h : (doubling : ℝ →L[ℝ] ℝ) = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hi : (doubling.symm : ℝ →L[ℝ] ℝ) = (1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change (2 : ℝ)⁻¹ * x = (1/2 : ℝ) * x
    norm_num
  rw [h, hi]
  norm_num [norm_smul]

theorem doublingMinimum : YAND.leastSingularValue doubling = 2 := by
  rw [YAND.leastSingularValue_eq_inv_norm, doublingNorms.2]
  norm_num

/-- The Euclidean quadratic constant changes by 2, even for scalar coordinates. -/
theorem doublingQuadratic {x x' : ℝ} {C : ℝ}
    (h : ‖(2 : ℝ) * x'‖ ≤ C * ‖(2 : ℝ) * x‖^2) :
    ‖x'‖ ≤ (2 * C) * ‖x‖^2 := by
  have hh : ‖doubling x' - 0‖ ≤ C * ‖doubling x - 0‖^2 := by
    change ‖(2 : ℝ) * x' - 0‖ ≤ C * ‖(2 : ℝ) * x - 0‖^2
    simpa only [sub_zero] using h
  have hr := YAND.quadratic_error_transfer doubling hh
  rw [doublingNorms.1, doublingNorms.2] at hr
  simpa only [map_zero, sub_zero, show (1/2 : ℝ) * C * 2^2 = 2*C by ring] using hr

end CoordinateValidation

#print axioms CoordinateValidation.coordinateTransfer
#print axioms CoordinateValidation.standardMinimum
#print axioms CoordinateValidation.identityMinimum
#print axioms CoordinateValidation.doublingNorms
#print axioms CoordinateValidation.doublingMinimum
#print axioms CoordinateValidation.doublingQuadratic
