import YAND
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace PointCovarianceValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unimodularC3
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x)
    (hH : IsUnit (YAND.parametricFundamentalField X ξ x).det)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1) :
    YAND.parametricAffineNormal (fun y => A (X y) + b) (A ∘ ξ) x =
      A (YAND.parametricAffineNormal X ξ x) := by
  simpa only [hA, YAND.affineAmbientFactor_one, one_smul] using
    YAND.parametricAffineNormal_ambientAffine hX hξ t ht hH A b

private noncomputable def P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private def e : Fin 1 → ℝ := fun _ => 1
private noncomputable def nonlinear (u : Fin 1 → ℝ) : Fin 1 → ℝ := u + (P u)^2 • e

private theorem nonlinear_zero : nonlinear 0 = 0 := by simp [nonlinear]
private theorem nonlinear_smooth : ContDiff ℝ ∞ nonlinear :=
  contDiff_id.add ((P.contDiff.pow 2).smul contDiff_const)
private theorem nonlinear_derivative : fderiv ℝ nonlinear 0 = ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  have hh := (hasFDerivAt_id (0 : Fin 1 → ℝ)).add (((P.hasFDerivAt (x := 0)).pow 2).smul_const e)
  have he : (id + fun y : Fin 1 → ℝ => P y ^ 2 • e) = nonlinear := rfl
  rw [he] at hh
  simpa using hh.fderiv

/-- u↦u+u² is only locally invertible: the actual C³ point value still agrees. -/
theorem nonlinearCoordinates
    {X ξ : (Fin 1 → ℝ) → ((Fin 1 ⊕ Unit) → ℝ)}
    (hX : ContDiffAt ℝ 3 X 0) (hξ : ContDiffAt ℝ 1 ξ 0)
    (t : YAND.AffineTransversal (fderiv ℝ X 0)) (ht : t.vector = ξ 0)
    (hH : IsUnit (YAND.parametricFundamentalField X ξ 0).det) :
    YAND.parametricAffineNormal (X ∘ nonlinear) (ξ ∘ nonlinear) 0 =
      YAND.parametricAffineNormal X ξ 0 := by
  have hz := nonlinear_zero
  have hJ : fderiv ℝ nonlinear 0 = (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ)).toContinuousLinearMap :=
    nonlinear_derivative
  let t' : YAND.AffineTransversal (fderiv ℝ X (nonlinear 0)) :=
    t.congrLinear (by rw [hz])
  have ht' : t'.vector = ξ (nonlinear 0) := by
    change t.vector = ξ (nonlinear 0)
    rw [hz]; exact ht
  have hh := YAND.parametricAffineNormal_reparametrize
    (X := X) (ξ := ξ) (φ := nonlinear) (x := 0)
    (by rwa [hz]) (by rwa [hz]) (nonlinear_smooth.contDiffAt.of_le (by norm_num))
    (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ)) hJ
    t' ht' (by rwa [hz])
  simpa only [hz] using hh

theorem initialFieldC3
    {X ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x) (hζ : ContDiffAt ℝ 1 ζ x)
    (t s : YAND.AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x) (hs : s.vector = ζ x)
    (hH : IsUnit (YAND.parametricFundamentalMatrix t).det)
    (htθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (hsθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) s.vector).det) :
    YAND.parametricAffineNormal X ζ x = YAND.parametricAffineNormal X ξ x :=
  YAND.parametricAffineNormal_initialField_independent_at hX hξ hζ t s ht hs hH htθ hsθ

/-- Ambient determinant 4 in dimension 3 changes a surface normal magnitude by 1/2. -/
theorem nonunitVolumeFactor : YAND.affineAmbientFactor (Fin 2) 4 = 1 / 2 := by
  let q : ℝ := (16 : ℝ) ^ ((4 : ℝ)⁻¹)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hp : q ^ 4 = (2 : ℝ) ^ 4 := by
    have hh := Real.rpow_inv_natCast_pow (x := (16 : ℝ)) (by norm_num) (by norm_num : 4 ≠ 0)
    norm_num at hh ⊢
  have he : q = 2 := (pow_left_inj₀ hq.le (by norm_num) (by norm_num : 4 ≠ 0)).mp hp
  have hb : YAND.affineAmbientFactor (Fin 2) 4 = q⁻¹ := by
    norm_num [YAND.affineAmbientFactor, q]
  rw [hb, he]
  norm_num

end PointCovarianceValidation
#print axioms PointCovarianceValidation.unimodularC3
#print axioms PointCovarianceValidation.nonlinearCoordinates
#print axioms PointCovarianceValidation.initialFieldC3
#print axioms PointCovarianceValidation.nonunitVolumeFactor
