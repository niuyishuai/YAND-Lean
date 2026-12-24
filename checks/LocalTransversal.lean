import YAND

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace LocalTransversalValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem immersionHasPositiveFrame
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (hi : Function.Injective L) :
    ∃ t : YAND.AffineTransversal L, 0 < (YAND.transversalFrameMatrix L t.vector).det :=
  YAND.exists_positive_transversal L hi

theorem inverseFrameIsActualTransversal
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (h : IsUnit (YAND.transversalFrameMatrix L ξ).det) :
    ∀ w, ∃! q : (ι → ℝ) × ℝ, L q.1 + q.2 • ξ = w :=
  (YAND.AffineTransversal.ofFrameDet L ξ h).decomposition_unique

theorem unitVolumeKeepsNondegeneracy
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (YAND.parametricFundamentalMatrix t).det) :
    (YAND.transversalFrameMatrix (fderiv ℝ X x) (YAND.unitVolumeTransversal t).vector).det = 1 ∧
    IsUnit (YAND.parametricFundamentalMatrix (YAND.unitVolumeTransversal t)).det :=
  ⟨YAND.unitVolumeTransversal_det t, YAND.unitVolumeTransversal_nondegenerate t hH⟩

theorem pointDataGivesSmoothUniquePatch
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ)) (x : ι → ℝ)
    (hU : IsOpen U) (hx : x ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (t : YAND.AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (YAND.parametricFundamentalMatrix t).det) :
    ∃ V : Set (ι → ℝ), V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧
      ∃ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ), ContDiffOn ℝ ∞ η V ∧
        YAND.IsParametricBlaschkeFieldOn X V η ∧
        ∀ ζ, YAND.IsParametricBlaschkeFieldOn X V ζ → Set.EqOn ζ η V :=
  YAND.parametricBlaschke_local_existsUnique hU hx hX t hH

theorem emptyTangentNegativeInitialFrame :
    ∃ t : YAND.AffineTransversal
        (fderiv ℝ (fun _ : Fin 0 → ℝ => (0 : (Fin 0 ⊕ Unit) → ℝ)) 0),
      (YAND.transversalFrameMatrix
        (fderiv ℝ (fun _ : Fin 0 → ℝ => (0 : (Fin 0 ⊕ Unit) → ℝ)) 0) t.vector).det = -3 ∧
      (YAND.transversalFrameMatrix
        (fderiv ℝ (fun _ : Fin 0 → ℝ => (0 : (Fin 0 ⊕ Unit) → ℝ)) 0)
        (YAND.unitVolumeTransversal t).vector).det = 1 ∧
      IsUnit (YAND.parametricFundamentalMatrix (YAND.unitVolumeTransversal t)).det := by
  have : Subsingleton (Fin 0 ⊕ Unit) := ⟨by
    intro a b
    cases a with
    | inl i => exact Fin.elim0 i
    | inr a => cases b with
      | inl i => exact Fin.elim0 i
      | inr b => congr⟩
  let X : (Fin 0 → ℝ) → ((Fin 0 ⊕ Unit) → ℝ) := fun _ => 0
  have hd : (YAND.transversalFrameMatrix (fderiv ℝ X 0) (-3)).det = -3 := by
    rw [Matrix.det_eq_elem_of_subsingleton _ (Sum.inr ())]
    rfl
  let t := YAND.AffineTransversal.ofFrameDet (fderiv ℝ X 0) (-3)
    (isUnit_iff_ne_zero.mpr (by rw [hd]; norm_num))
  have hh : IsUnit (YAND.parametricFundamentalMatrix t).det := by simp
  exact ⟨t, hd, YAND.unitVolumeTransversal_det t, YAND.unitVolumeTransversal_nondegenerate t hh⟩

end LocalTransversalValidation

#print axioms LocalTransversalValidation.immersionHasPositiveFrame
#print axioms LocalTransversalValidation.inverseFrameIsActualTransversal
#print axioms LocalTransversalValidation.unitVolumeKeepsNondegeneracy
#print axioms LocalTransversalValidation.pointDataGivesSmoothUniquePatch
#print axioms LocalTransversalValidation.emptyTangentNegativeInitialFrame
