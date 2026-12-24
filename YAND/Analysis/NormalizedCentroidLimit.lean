import YAND.Analysis.MomentProfileZero
import YAND.Analysis.NormalizedSectionMoments
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem NormalizedSectionModel.volumeProfile_zero_pos {f : E → ℝ} (m : NormalizedSectionModel f) :
    0 < m.volumeProfile 0 := by
  rw [m.volumeProfile_zero]
  have harea : 0 < (volume : Measure E).toSphere.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
      (measure_ne_top _ _)
  apply mul_pos harea
  exact div_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _)
    (Nat.cast_pos.mpr Module.finrank_pos)

/-- The ordinary average of the actual local sublevel set is the ratio of its proven moments. -/
theorem NormalizedSectionModel.section_average {f : E → ℝ} (m : NormalizedSectionModel f)
    {s : ℝ} (hs : 0 < s) (hsmall : s < m.scaleRadius) :
    (⨍ y in m.rescaledSublevel s, y) = (m.volumeProfile s)⁻¹ • m.momentProfile s := by
  have hsabs : |s| < m.scaleRadius := by simpa only [abs_of_pos hs] using hsmall
  have hpos (θ : sphere (0 : E) 1) : 0 < m.radius (s, (θ : E)) :=
    lt_trans zero_lt_one (m.radius_bounds s hsabs θ (by simp)).1
  rw [setAverage_eq, m.section_eq_radialBody hs hsmall,
    radialBody_volumeReal volume (m.continuous_radius hsabs) hpos,
    radialBody_firstMoment volume (m.continuous_radius hsabs) hpos]
  rfl

/-- The actual normalized slice centroid has a first-order limit determined by the cubic jet.
The remaining tensor contraction and coordinate transport are separate steps. -/
theorem NormalizedSectionModel.centroid_scaled_tendsto {f : E → ℝ} (m : NormalizedSectionModel f) :
    Tendsto (fun s : ℝ => s⁻¹ • (⨍ y in m.rescaledSublevel s, y)) (𝓝[>] 0)
      (𝓝 ((m.volumeProfile 0)⁻¹ •
        (∫ θ : sphere (0 : E) 1, (Real.sqrt 2 ^ Module.finrank ℝ E *
          (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3)) • (θ : E)
          ∂(volume : Measure E).toSphere))) := by
  have hM := m.hasDerivAt_momentProfile.tendsto_slope_zero_right
  simp only [zero_add, m.momentProfile_zero, sub_zero] at hM
  have hV := (m.hasDerivAt_volumeProfile_zero.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).inv₀ m.volumeProfile_zero_pos.ne'
  apply (hV.smul hM).congr'
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < m.scaleRadius :=
    (show ∀ᶠ s : ℝ in 𝓝 0, s < m.scaleRadius from Iio_mem_nhds m.scaleRadius_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with s hs hss
  rw [m.section_average hs hss, smul_comm]

end YAND
