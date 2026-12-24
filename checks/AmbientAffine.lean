import YAND

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace AmbientAffineValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem actualAffineDifferentials
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) (x u v : ι → ℝ) :
    fderiv ℝ (fun y => A (X y) + b) x = A.toContinuousLinearMap.comp (fderiv ℝ X x) ∧
    fderiv ℝ (fderiv ℝ (fun y => A (X y) + b)) x u v = A (fderiv ℝ (fderiv ℝ X) x u v) :=
  ⟨YAND.fderiv_ambientAffine A b X x, YAND.secondFDeriv_ambientAffine A b X x u v⟩

omit [DecidableEq ι] in
theorem actualGaussConnectionInvariant
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x))
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (s : YAND.AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x)) (hs : s.vector = A t.vector) :
    (∀ u v, YAND.fundamentalFormAt s u v = YAND.fundamentalFormAt t u v) ∧
    (∀ V u, YAND.inducedConnectionAt s V u = YAND.inducedConnectionAt t V u) ∧
    ∀ ξ u, YAND.transversalConnectionAt s (A ∘ ξ) u = YAND.transversalConnectionAt t ξ u :=
  ⟨YAND.fundamentalFormAt_ambientAffine t A b s hs,
    YAND.inducedConnectionAt_ambientAffine t A b s hs,
    YAND.transversalConnectionAt_ambientAffine t A b s hs⟩

theorem transportedBlaschke
    (X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
    (hη : YAND.IsParametricBlaschkeFieldOn X U η)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1) :
    YAND.IsParametricBlaschkeFieldOn (fun y => A (X y) + b) U (A ∘ η) :=
  hη.ambientAffine A b hA

theorem arbitraryCandidateIdentification
    (X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hη : YAND.IsParametricBlaschkeFieldOn X U η)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1)
    (hζ : YAND.IsParametricBlaschkeFieldOn (fun y => A (X y) + b) U ζ) :
    Set.EqOn ζ (A ∘ η) U :=
  YAND.blaschkeField_ambientAffine_unique hU hX hη A b hA hζ

theorem generalDeterminantFactor
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) :
    (YAND.transversalFrameMatrix (A.toContinuousLinearMap.comp L) (A ξ)).det =
      (LinearMap.toMatrix' A.toLinearMap).det * (YAND.transversalFrameMatrix L ξ).det :=
  YAND.transversalFrameMatrix_det_linearImage L ξ A

private def shearLinear (c : ℝ) : ((Fin 1 ⊕ Unit) → ℝ) ≃ₗ[ℝ] ((Fin 1 ⊕ Unit) → ℝ) where
  toFun w := Sum.elim (fun i => w (Sum.inl i) + c * w (Sum.inr ())) (fun _ => w (Sum.inr ()))
  invFun w := Sum.elim (fun i => w (Sum.inl i) - c * w (Sum.inr ())) (fun _ => w (Sum.inr ()))
  left_inv w := by funext i; cases i <;> simp
  right_inv w := by funext i; cases i <;> simp
  map_add' u v := by
    funext i
    cases i <;> simp [mul_add]
    all_goals ring
  map_smul' r w := by
    funext i
    cases i <;> simp [smul_eq_mul]
    all_goals ring

theorem nonorthogonalShearExample :
    ∃ A : ((Fin 1 ⊕ Unit) → ℝ) ≃L[ℝ] ((Fin 1 ⊕ Unit) → ℝ),
      (LinearMap.toMatrix' A.toLinearMap).det = 1 ∧
      A (Pi.single (Sum.inr ()) 1) (Sum.inl 0) = 2 ∧
      A (Pi.single (Sum.inr ()) 1) (Sum.inr ()) = 1 := by
  let A := (shearLinear 2).toContinuousLinearEquiv
  have hm : LinearMap.toMatrix' A.toLinearMap = YAND.transversalChangeMatrix 1 (fun _ : Fin 1 => 2) := by
    ext i j
    cases i <;> cases j <;>
      simp [A, shearLinear, LinearMap.toMatrix'_apply, YAND.transversalChangeMatrix,
        Matrix.one_apply, Pi.single_apply]
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hm, YAND.transversalChangeMatrix_det]
  · norm_num [A, shearLinear, Pi.single_apply]
  · norm_num [A, shearLinear, Pi.single_apply]

end AmbientAffineValidation

#print axioms AmbientAffineValidation.actualAffineDifferentials
#print axioms AmbientAffineValidation.actualGaussConnectionInvariant
#print axioms AmbientAffineValidation.transportedBlaschke
#print axioms AmbientAffineValidation.arbitraryCandidateIdentification
#print axioms AmbientAffineValidation.generalDeterminantFactor
#print axioms AmbientAffineValidation.nonorthogonalShearExample
