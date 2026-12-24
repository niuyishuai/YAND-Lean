import YAND
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace CentroidTransportValidation
open YAND

/-- Negative determinant is permitted: reflection changes the centroid by its actual sign. -/
theorem reflection (s : Set ℝ) : (⨍ y in (fun x : ℝ => -x) '' s, y) = -(⨍ x in s, x) := by
  have h := setAverage_linearEquiv_image
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) volume s
  simpa using h

theorem compactImage (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (A '' closedBall z 1) ∧ 0 < volume (A '' closedBall z 1) ∧
      volume (A '' closedBall z 1) < ⊤ ∧
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) => y) (A '' closedBall z 1) := by
  apply compact_linearEquiv_image_hasMoments A volume (isCompact_closedBall z 1)
  exact (measure_ball_pos volume z zero_lt_one).trans_le (measure_mono ball_subset_closedBall)

theorem actualHeight {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (m : NormalizedSectionModel (f ∘ A)) (hf : ContDiffAt ℝ 3 f 0)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Tendsto (fun h : ℝ => h⁻¹ • (⨍ x in linearLocalSublevel f A m.ballRadius h, x))
      (𝓝[>] 0) (𝓝 (A ((-1 / ((n : ℝ) + 2)) •
        ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ A))) 0 (b i) (b j) (b j)) • b i))) := by
  simpa using m.linearLocalSublevel_centroid_height_tendsto_trace A hf b

end CentroidTransportValidation
#print axioms CentroidTransportValidation.reflection
#print axioms CentroidTransportValidation.compactImage
#print axioms CentroidTransportValidation.actualHeight
