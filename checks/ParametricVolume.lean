import YAND

open Matrix
open scoped Matrix.Norms.Elementwise
namespace ParametricVolumeValidation

theorem actualFrameNonzero (ι : Type*) [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (t : YAND.AffineTransversal L) :
    (YAND.transversalFrameMatrix L t.vector).det ≠ 0 :=
  (YAND.transversalFrameMatrix_det_isUnit L t).ne_zero

theorem actualSymmetricVolume (ι : Type*) [Fintype ι] [DecidableEq ι]
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (hX : ContDiffAt ℝ 2 X x)
    (hH : (YAND.parametricFundamentalMatrix t).det ≠ 0)
    (hθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) t.vector).det) (Z : ι → ℝ) :
    (YAND.parametricFundamentalMatrix t).IsSymm ∧
    0 < (YAND.transversalFrameMatrix (fderiv ℝ X x)
      (YAND.volumeNormalizedTransversal t hH.isUnit hθ Z).vector).det ∧
    (YAND.transversalFrameMatrix (fderiv ℝ X x)
      (YAND.volumeNormalizedTransversal t hH.isUnit hθ Z).vector).det =
      Real.sqrt |(YAND.parametricFundamentalMatrix
        (YAND.volumeNormalizedTransversal t hH.isUnit hθ Z)).det| :=
  ⟨YAND.parametricFundamentalMatrix_symmetric t hX,
    YAND.volumeNormalizedTransversal_volume t hH.isUnit hθ Z⟩

theorem actualScaleUnique (ι : Type*) [Fintype ι] [DecidableEq ι]
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (t : YAND.AffineTransversal (fderiv ℝ X x))
    (hH : (YAND.parametricFundamentalMatrix t).det ≠ 0)
    (hθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (a : ℝ) (ha : 0 < a) (Z : ι → ℝ)
    (hv : (YAND.transversalFrameMatrix (fderiv ℝ X x) (t.change a ha.ne' Z).vector).det =
      Real.sqrt |(YAND.parametricFundamentalMatrix (t.change a ha.ne' Z)).det|) :
    a = YAND.affineTransversalScale (YAND.parametricFundamentalMatrix t)
      (YAND.transversalFrameMatrix (fderiv ℝ X x) t.vector).det :=
  YAND.volumeNormalization_scale_unique t hH.isUnit hθ a ha Z hv

theorem negativeDetNonUnitVolume :
    YAND.affineTransversalScale !![4, 0; 0, -16] 2 = 2 := by
  symm
  apply YAND.affineTransversalScale_unique_of_volume
    (by norm_num [Matrix.det_fin_two]) (by norm_num) (by norm_num)
  norm_num [Matrix.det_smul, Matrix.det_fin_two]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

theorem emptyTangentVolume :
    YAND.affineTransversalScale (1 : Matrix (Fin 0) (Fin 0) ℝ) 2 = (1 / 2 : ℝ) := by
  symm
  apply YAND.affineTransversalScale_unique_of_volume
    (by simp) (by norm_num) (by norm_num)
  norm_num

theorem graphScaleCompatibility (ι : Type*) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    YAND.affineTransversalScale A 1 = YAND.affineGraphScale A :=
  YAND.affineTransversalScale_one A

end ParametricVolumeValidation

#print axioms ParametricVolumeValidation.actualFrameNonzero
#print axioms ParametricVolumeValidation.actualSymmetricVolume
#print axioms ParametricVolumeValidation.actualScaleUnique
#print axioms ParametricVolumeValidation.negativeDetNonUnitVolume
#print axioms ParametricVolumeValidation.emptyTangentVolume
#print axioms ParametricVolumeValidation.graphScaleCompatibility
