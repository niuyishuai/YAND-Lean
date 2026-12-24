import YAND.AffineGeometry.QuadraticPotential
import YAND.AffineGeometry.HigherNormalCoordinates
import YAND.AffineGeometry.LevelNormalDirection

open Module Matrix
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem positiveOperator_inverse_inner_pos (A : E →L[ℝ] E)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) {g : E} (hg : g ≠ 0) :
    0 < ⟪g, (positiveOperatorEquiv A hpos).symm g⟫_ℝ := by
  let Q := positiveOperatorEquiv A hpos
  have hy : Q.symm g ≠ 0 := by
    intro h
    have he := congrArg Q h
    exact hg (by simpa using he)
  have hp := hpos (Q.symm g) hy
  change 0 < ⟪Q (Q.symm g), Q.symm g⟫_ℝ at hp
  simpa [Q] using hp

/-- The exact positive Newton multiplier of the normalized affine direction. -/
theorem quadraticPotential_affineDirection
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (b : E) (c : ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : A x + b ≠ 0) :
    analyticAffineDirection (quadraticPotential A b c) x (A x + b) hdim hg =
      (‖A x + b‖ / ⟪A x + b, (positiveOperatorEquiv A hpos).symm (A x + b)⟫_ℝ) •
        (-(positiveOperatorEquiv A hpos).symm (A x + b)) := by
  let g := A x + b
  let Q := positiveOperatorEquiv A hpos
  let a := ‖g‖ / ⟪g, Q.symm g⟫_ℝ
  let d := a • (-Q.symm g)
  have hs : 0 < ⟪g, Q.symm g⟫_ℝ := positiveOperator_inverse_inner_pos A hpos hg
  have hgd : ⟪g, d⟫_ℝ = -‖g‖ := by
    simp only [d, a, inner_smul_right, inner_neg_right]
    field_simp
  have hAd : A d = (-a) • g := by
    change Q (a • (-Q.symm g)) = _
    simp
  have hf : ContDiffAt ℝ 3 (quadraticPotential A b c) x :=
    (quadraticPotential_contDiff A b c 3).contDiffAt
  have hgrad := quadraticPotential_hasFDerivAt A hA b c x
  have hH := quadraticPotential_tangent_nondegenerate A hA hpos b c x g
  obtain ⟨e, he⟩ := exists_normalAligned_orthonormalBasis hdim hg
  let C := orthonormalCoordinateFrame e
  let F := normalCoordinateFunction e (quadraticPotential A b c) x
  let w := C.symm d
  have hw : C w = d := C.apply_symm_apply d
  have hw2 : w.2 = -1 := by
    have hh := normalAligned_coordinate_inner hg he w
    change ⟪g, C w⟫_ℝ = ‖g‖ * w.2 at hh
    rw [hw, hgd] at hh
    have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
    nlinarith
  have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro t
    rw [normalCoordinateFunction_thirdFDeriv hf, quadraticPotential_thirdFDeriv A hA]
    simp
  have hrow (i : ι) : fderiv ℝ (fderiv ℝ F) 0 (Pi.single i 1, 0) w = 0 := by
    rw [normalCoordinateFunction_secondFDeriv (hf.of_le (by norm_num)),
      quadraticPotential_secondFDeriv A hA]
    change ⟪A (C (Pi.single i 1, 0)), C w⟫_ℝ = 0
    have hsym : ⟪A (C (Pi.single i 1, 0)), d⟫_ℝ =
        ⟪C (Pi.single i 1, 0), A d⟫_ℝ := hA _ _
    rw [hw, hsym, hAd, inner_smul_right]
    have ht : ⟪g, C (Pi.single i 1, 0)⟫_ℝ = 0 :=
      (normalAligned_coordinate_tangent_iff hg he (Pi.single i 1, 0)).2 rfl
    rw [real_inner_comm, ht, mul_zero]
  have hHF := (normalCoordinateFunction_tangent_nondegenerate (hf.of_le (by norm_num)) hg he).1 hH
  rw [analyticAffineDirection_eq_inFrame hdim hf hgrad hg hH e he,
    levelAffineDirection_eq_of_zero_third ‖g‖ hHF h3 hw2 hrow]
  exact hw

end YAND
