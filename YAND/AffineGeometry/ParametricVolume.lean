import YAND.AffineGeometry.TransversalScale
import YAND.AffineGeometry.ParametricVolumeFrame
import YAND.AffineGeometry.TransversalChange

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}

/-- Coordinate entries of the actual Gauss fundamental form. -/
noncomputable def parametricFundamentalMatrix (t : AffineTransversal (fderiv ℝ X x)) :
    Matrix ι ι ℝ := fun i j => fundamentalFormAt t (Pi.single i 1) (Pi.single j 1)

theorem parametricFundamentalMatrix_symmetric (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) : (parametricFundamentalMatrix t).IsSymm := by
  ext i j
  exact fundamentalFormAt_symmetric t hX _ _

theorem parametricFundamentalMatrix_change (t : AffineTransversal (fderiv ℝ X x))
    (a : ℝ) (ha : a ≠ 0) (Z : ι → ℝ) :
    parametricFundamentalMatrix (t.change a ha Z) = a⁻¹ • parametricFundamentalMatrix t := by
  ext i j
  change fundamentalFormAt (t.change a ha Z) (Pi.single i 1) (Pi.single j 1) =
    a⁻¹ * fundamentalFormAt t (Pi.single i 1) (Pi.single j 1)
  simpa only [div_eq_mul_inv, mul_comm] using
    fundamentalFormAt_change t (t.change a ha Z) ha Z rfl (Pi.single i 1) (Pi.single j 1)

/-- Volume normalization leaves the tangential displacement free; the equiaffine equation is separate. -/
noncomputable def volumeNormalizedTransversal (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det) (Z : ι → ℝ) :
    AffineTransversal (fderiv ℝ X x) :=
  t.change (affineTransversalScale (parametricFundamentalMatrix t)
    (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (affineTransversalScale_pos hH hθ).ne' Z

theorem volumeNormalizedTransversal_volume (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det) (Z : ι → ℝ) :
    0 < (transversalFrameMatrix (fderiv ℝ X x) (volumeNormalizedTransversal t hH hθ Z).vector).det ∧
    (transversalFrameMatrix (fderiv ℝ X x) (volumeNormalizedTransversal t hH hθ Z).vector).det =
      Real.sqrt |(parametricFundamentalMatrix (volumeNormalizedTransversal t hH hθ Z)).det| := by
  let A := parametricFundamentalMatrix t
  let θ := (transversalFrameMatrix (fderiv ℝ X x) t.vector).det
  let a := affineTransversalScale A θ
  have hframe : (transversalFrameMatrix (fderiv ℝ X x)
      (volumeNormalizedTransversal t hH hθ Z).vector).det = a * θ :=
    transversalFrameMatrix_det_change _ _ _ _
  have hmetric : parametricFundamentalMatrix (volumeNormalizedTransversal t hH hθ Z) = a⁻¹ • A :=
    parametricFundamentalMatrix_change t a (affineTransversalScale_pos hH hθ).ne' Z
  rw [hframe, hmetric]
  exact ⟨mul_pos (affineTransversalScale_pos hH hθ) hθ, affineTransversalScale_volume hH hθ⟩

theorem volumeNormalization_scale_unique (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (a : ℝ) (ha : 0 < a) (Z : ι → ℝ)
    (hv : (transversalFrameMatrix (fderiv ℝ X x) (t.change a ha.ne' Z).vector).det =
      Real.sqrt |(parametricFundamentalMatrix (t.change a ha.ne' Z)).det|) :
    a = affineTransversalScale (parametricFundamentalMatrix t)
      (transversalFrameMatrix (fderiv ℝ X x) t.vector).det := by
  apply affineTransversalScale_unique_of_volume hH ha hθ
  rw [parametricFundamentalMatrix_change] at hv
  exact (transversalFrameMatrix_det_change _ _ _ _).symm.trans hv

end YAND
