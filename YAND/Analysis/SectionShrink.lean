import YAND.Analysis.PhysicalSection
import YAND.Analysis.LocalCentroidTrace
import YAND.Analysis.NormalizedSectionMoments

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual normalized section is uniformly bounded, from its constructed radial model. -/
theorem NormalizedSectionModel.norm_le_two {f : E → ℝ} (m : NormalizedSectionModel f)
    {s : ℝ} (hs : 0 < s) (hsmall : s < m.scaleRadius) {y : E}
    (hy : y ∈ m.rescaledSublevel s) : ‖y‖ ≤ 2 := by
  rw [m.section_eq_radialBody hs hsmall] at hy
  rcases hy with ⟨⟨θ, t⟩, rfl⟩
  have hr := m.radius_bounds s (by simpa only [abs_of_pos hs] using hsmall) θ (by simp)
  have htR : 0 ≤ (t : ℝ) * m.radius (s, (θ : E)) := mul_nonneg t.property.1 (by linarith)
  have hnθ : ‖(θ : E)‖ = 1 := by simp
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg htR, hnθ, mul_one]
  exact (mul_le_of_le_one_left (by linarith : 0 ≤ m.radius (s, (θ : E))) t.property.2).trans hr.2.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Quantitative shrinking in the original coordinates. -/
theorem NormalizedSectionModel.linearLocalSublevel_norm_le {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A)) {s : ℝ}
    (hs : 0 < s) (hsmall : s < m.scaleRadius) {x : E}
    (hx : x ∈ linearLocalSublevel f A m.ballRadius (s ^ 2)) :
    ‖x‖ ≤ ‖A.toContinuousLinearMap‖ * (s * 2) := by
  rw [m.linearLocalSublevel_eq_image A hs.ne'] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change ‖A (s • y)‖ ≤ _
  calc
    ‖A (s • y)‖ ≤ ‖A.toContinuousLinearMap‖ * ‖s • y‖ := A.toContinuousLinearMap.le_opNorm _
    _ = ‖A.toContinuousLinearMap‖ * (s * ‖y‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    _ ≤ ‖A.toContinuousLinearMap‖ * (s * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (m.norm_le_two hs hsmall hy) hs.le)
        (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every sufficiently small actual local section, lifted to height -h, lies in any neighborhood. -/
theorem NormalizedSectionModel.linearLocalSublevel_lift_shrinks {f : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (f ∘ A))
    (U : Set (E × ℝ)) (hU : U ∈ 𝓝 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ linearLocalSublevel f A m.ballRadius h, (x, -h) ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have hc : Continuous (fun h : ℝ => ‖A.toContinuousLinearMap‖ * (Real.sqrt h * 2) + h) := by fun_prop
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖A.toContinuousLinearMap‖ * (Real.sqrt h * 2) + h < ε := by
    have he : ∀ᶠ h : ℝ in 𝓝 0, ‖A.toContinuousLinearMap‖ * (Real.sqrt h * 2) + h < ε :=
      hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
    exact he.filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Real.sqrt h < m.scaleRadius :=
    tendsto_sqrt_nhdsGT_zero.eventually
      ((show ∀ᶠ s : ℝ in 𝓝 0, s < m.scaleRadius from Iio_mem_nhds m.scaleRadius_pos).filter_mono
        nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hb, hs] with h hh hb hs
  intro x hx
  have hhpos : 0 < h := hh
  have hn : ‖x‖ ≤ ‖A.toContinuousLinearMap‖ * (Real.sqrt h * 2) :=
    m.linearLocalSublevel_norm_le A (Real.sqrt_pos.mpr hhpos) hs
      (by simpa only [Real.sq_sqrt hhpos.le] using hx)
  apply hεU
  simp only [mem_ball, dist_zero_right, Prod.norm_def, norm_neg, Real.norm_eq_abs, abs_of_pos hhpos]
  apply max_lt
  · linarith
  · have : 0 ≤ ‖A.toContinuousLinearMap‖ * (Real.sqrt h * 2) := by positivity
    linarith

end YAND
