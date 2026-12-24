import YAND

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace ParametricNormalValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actualInverseCoordinates
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (t : YAND.AffineTransversal L) (w : (ι ⊕ Unit) → ℝ) :
    ((YAND.transversalFrameMatrix L t.vector)⁻¹ *ᵥ w) (Sum.inr ()) = t.conormal w ∧
    (∀ i, ((YAND.transversalFrameMatrix L t.vector)⁻¹ *ᵥ w) (Sum.inl i) = t.tangentProjection w i) := by
  rw [t.inverseFrame_coordinates]
  exact ⟨rfl, fun _ => rfl⟩

theorem actualFundamentalAndConnection
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x) :
    YAND.parametricFundamentalField X ξ x = YAND.parametricFundamentalMatrix t ∧
    ∀ i, YAND.parametricConnectionField X ξ x i = YAND.transversalConnectionAt t ξ (Pi.single i 1) :=
  ⟨YAND.parametricFundamentalField_eq t hξ, YAND.parametricConnectionField_eq t hξ⟩

theorem correctionUnique
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (YAND.parametricFundamentalMatrix t).det) (l : (ι → ℝ) →L[ℝ] ℝ) :
    ∃! Z : ι → ℝ, ∀ u, YAND.fundamentalFormAt t u Z + l u = 0 :=
  ⟨YAND.fundamentalCorrection t l, YAND.fundamentalCorrection_equation t hH l,
    fun Z hZ => YAND.fundamentalCorrection_unique t hH l Z hZ⟩

theorem actualC1VolumeAndTau
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x)
    (hX : ContDiffAt ℝ 4 X x) (hξsmooth : ContDiffAt ℝ 2 ξ x)
    (hH : IsUnit (YAND.parametricFundamentalMatrix t).det)
    (hθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) t.vector).det) :
    ∃ s : YAND.AffineTransversal (fderiv ℝ X x),
      s.vector = YAND.parametricAffineNormal X ξ x ∧
      ContDiffAt ℝ 1 (YAND.parametricAffineNormal X ξ) x ∧
      0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) s.vector).det ∧
      (YAND.transversalFrameMatrix (fderiv ℝ X x) s.vector).det =
        Real.sqrt |(YAND.parametricFundamentalMatrix s).det| ∧
      ∀ u, YAND.transversalConnectionAt s (YAND.parametricAffineNormal X ξ) u = 0 := by
  have ht : IsUnit (YAND.transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det := by
    rw [← hξ]; exact YAND.transversalFrameMatrix_det_isUnit _ t
  have hh : IsUnit (YAND.parametricFundamentalField X ξ x).det := by
    rw [YAND.parametricFundamentalField_eq t hξ]; exact hH
  obtain ⟨hp, hv⟩ := YAND.parametricNormalTransversal_volume t ξ hH hθ
  exact ⟨YAND.parametricNormalTransversal t ξ hH hθ,
    YAND.parametricNormalTransversal_vector t hξ hH hθ,
    YAND.parametricAffineNormal_contDiffAt 1 hX hξsmooth ht hh, hp, hv,
    YAND.parametricAffineNormal_transversalConnection_zero t hξ hX hξsmooth hH hθ⟩

theorem smoothActualNormal
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (hX : ContDiffAt ℝ ∞ X x) (hξ : ContDiffAt ℝ ∞ ξ x)
    (ht : IsUnit (YAND.transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (YAND.parametricFundamentalField X ξ x).det) :
    ContDiffAt ℝ ∞ (YAND.parametricAffineNormal X ξ) x :=
  YAND.parametricAffineNormal_smoothAt hX hξ ht hH

theorem emptyTangentNonUnitConormal :
    YAND.parametricConormal
      (fun _ : Fin 0 → ℝ => (0 : (Fin 0 ⊕ Unit) → ℝ))
      (fun _ : Fin 0 → ℝ => (2 : (Fin 0 ⊕ Unit) → ℝ)) 0 6 = 3 := by
  have : Subsingleton (Fin 0 ⊕ Unit) := ⟨by
    intro a b
    cases a with
    | inl i => exact Fin.elim0 i
    | inr a => cases b with
      | inl i => exact Fin.elim0 i
      | inr b => congr⟩
  norm_num [YAND.parametricConormal, Matrix.inv_subsingleton, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type,
    YAND.transversalFrameMatrix, Ring.inverse_eq_inv]

end ParametricNormalValidation

#print axioms ParametricNormalValidation.actualInverseCoordinates
#print axioms ParametricNormalValidation.actualFundamentalAndConnection
#print axioms ParametricNormalValidation.correctionUnique
#print axioms ParametricNormalValidation.actualC1VolumeAndTau
#print axioms ParametricNormalValidation.smoothActualNormal
#print axioms ParametricNormalValidation.emptyTangentNonUnitConormal
