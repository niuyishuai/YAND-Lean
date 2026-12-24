import YAND.Analysis.PhysicalSection
import YAND.Analysis.NormalizedCentroidTrace

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [Nonempty ι]

/-- The square-root scale approaches zero through strictly positive values. -/
theorem tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Real.sqrt_pos.mpr hh

/-- The actual local section has an ordinary centroid at all sufficiently small positive heights. -/
theorem NormalizedSectionModel.linearLocalSublevel_eventually_hasMoments {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      MeasurableSet (linearLocalSublevel f A m.ballRadius h) ∧
      0 < volume (linearLocalSublevel f A m.ballRadius h) ∧
      volume (linearLocalSublevel f A m.ballRadius h) < ⊤ ∧
      IntegrableOn (fun x : E => x) (linearLocalSublevel f A m.ballRadius h) := by
  have ht : ∀ᶠ h : ℝ in 𝓝[>] 0, Real.sqrt h < m.scaleRadius :=
    tendsto_sqrt_nhdsGT_zero.eventually
      ((show ∀ᶠ s : ℝ in 𝓝 0, s < m.scaleRadius from Iio_mem_nhds m.scaleRadius_pos).filter_mono
        nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, ht] with h hh hs
  simpa only [Real.sq_sqrt (le_of_lt hh)] using
    m.linearLocalSublevel_hasMoments A (Real.sqrt_pos.mpr hh) hs

/-- The real height h, rather than an auxiliary square-root parameter, has the precise centroid limit. -/
theorem NormalizedSectionModel.linearLocalSublevel_centroid_height_tendsto_trace {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A))
    (hf : ContDiffAt ℝ 3 f 0) (b : OrthonormalBasis ι ℝ E) :
    Tendsto (fun h : ℝ => h⁻¹ • (⨍ x in linearLocalSublevel f A m.ballRadius h, x))
      (𝓝[>] 0) (𝓝 (A ((-1 / ((Fintype.card ι : ℝ) + 2)) •
        ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ A))) 0 (b i) (b j) (b j)) • b i))) := by
  have hfA : ContDiffAt ℝ 3 (f ∘ A) 0 :=
    (show ContDiffAt ℝ 3 f (A 0) by simpa using hf).comp 0 A.contDiff.contDiffAt
  have ht := m.linearLocalSublevel_centroid_tendsto A (m.centroid_scaled_tendsto_trace hfA b)
  apply (ht.comp tendsto_sqrt_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply, Real.sq_sqrt (le_of_lt hh)]

end YAND
