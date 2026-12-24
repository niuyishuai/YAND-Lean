import YAND.Analysis.CentroidLinearChange
import YAND.Analysis.NormalizedSectionMoments

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The actual local sublevel set in the original coordinates, with a fixed ellipsoidal cutoff. -/
def linearLocalSublevel (f : E → ℝ) (A : E ≃L[ℝ] E) (δ h : ℝ) : Set E :=
  {x | ‖A.symm x‖ < δ ∧ f x ≤ h}

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact change of variables, including the whole localized sublevel set. -/
theorem NormalizedSectionModel.linearLocalSublevel_eq_image {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A)) {s : ℝ} (hs : s ≠ 0) :
    linearLocalSublevel f A m.ballRadius (s ^ 2) =
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 s hs)).trans A) '' m.rescaledSublevel s := by
  ext x
  constructor
  · intro hx
    refine ⟨s⁻¹ • A.symm x, ?_, ?_⟩
    · simpa [NormalizedSectionModel.rescaledSublevel, linearLocalSublevel,
        Function.comp_def, smul_smul, hs] using hx
    · simp [ContinuousLinearEquiv.smulLeft, smul_smul, hs]
  · rintro ⟨y, hy, rfl⟩
    simpa [NormalizedSectionModel.rescaledSublevel, linearLocalSublevel,
      Function.comp_def, ContinuousLinearEquiv.smulLeft] using hy

omit [Nontrivial E] in
theorem NormalizedSectionModel.linearLocalSublevel_average {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A)) {s : ℝ} (hs : s ≠ 0) :
    (⨍ x in linearLocalSublevel f A m.ballRadius (s ^ 2), x) =
      s • A (⨍ y in m.rescaledSublevel s, y) := by
  rw [m.linearLocalSublevel_eq_image A hs, setAverage_linearEquiv_image]
  simp [ContinuousLinearEquiv.smulLeft]

/-- The original-coordinate local section has an ordinary finite-volume centroid. -/
theorem NormalizedSectionModel.linearLocalSublevel_hasMoments {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A)) {s : ℝ}
    (hs : 0 < s) (hsmall : s < m.scaleRadius) :
    MeasurableSet (linearLocalSublevel f A m.ballRadius (s ^ 2)) ∧
      0 < volume (linearLocalSublevel f A m.ballRadius (s ^ 2)) ∧
      volume (linearLocalSublevel f A m.ballRadius (s ^ 2)) < ⊤ ∧
      IntegrableOn (fun x : E => x) (linearLocalSublevel f A m.ballRadius (s ^ 2)) := by
  rw [m.linearLocalSublevel_eq_image A hs.ne']
  apply compact_linearEquiv_image_hasMoments _ volume
  · rw [m.section_eq_radialBody hs hsmall]
    exact isCompact_radialBody (m.continuous_radius (by simpa [abs_of_pos hs] using hsmall))
  · exact (m.section_hasMoments volume hs hsmall).2.1

omit [Nontrivial E] in
/-- A proved normalized centroid limit transports to the actual local sublevel centroid. -/
theorem NormalizedSectionModel.linearLocalSublevel_centroid_tendsto {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A)) {v : E}
    (hv : Tendsto (fun s : ℝ => s⁻¹ • (⨍ y in m.rescaledSublevel s, y))
      (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun s : ℝ => (s ^ 2)⁻¹ •
      (⨍ x in linearLocalSublevel f A m.ballRadius (s ^ 2), x))
      (𝓝[>] 0) (𝓝 (A v)) := by
  apply (A.continuous.continuousAt.tendsto.comp hv).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  simp only [Function.comp_apply]
  rw [m.linearLocalSublevel_average A hs0, map_smul, smul_smul]
  congr 1
  field_simp

end YAND
