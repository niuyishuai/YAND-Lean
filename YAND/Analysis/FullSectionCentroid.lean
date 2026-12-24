import YAND.Analysis.SectionShrink
import YAND.Analysis.LocalCentroidTrace
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The paper's whole-section localization removes all remote components; both inclusions are proved. -/
theorem NormalizedSectionModel.fullSection_eventually_eq_local {Φ : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (Φ ∘ A)) (F : E × ℝ → ℝ)
    (hside : ∀ᶠ p : E × ℝ in 𝓝 0, F p ≤ F 0 ↔ p.2 ≤ -Φ p.1)
    (hloc : ∀ U ∈ 𝓝 (0 : E × ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ u : E, F (u, -h) ≤ F 0 → (u, -h) ∈ U) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      {u : E | F (u, -h) ≤ F 0} = linearLocalSublevel Φ A m.ballRadius h := by
  let U : Set (E × ℝ) := {p | F p ≤ F 0 ↔ p.2 ≤ -Φ p.1}
  have hU : U ∈ 𝓝 0 := hside
  let V : Set (E × ℝ) := {p | ‖A.symm p.1‖ < m.ballRadius}
  have hV : V ∈ 𝓝 0 := by
    have hc : ContinuousAt (fun p : E × ℝ => ‖A.symm p.1‖) 0 := by fun_prop
    exact hc.eventually (Iio_mem_nhds (by simpa using m.ballRadius_pos))
  filter_upwards [hloc U hU, hloc V hV, m.linearLocalSublevel_lift_shrinks A U hU] with h hFU hFV hBU
  ext u
  constructor
  · intro hu
    have hcut : ‖A.symm u‖ < m.ballRadius := hFV u hu
    have hle : -h ≤ -Φ u := (hFU u hu).mp hu
    exact ⟨hcut, neg_le_neg_iff.mp hle⟩
  · intro hu
    exact (hBU u hu).mpr (neg_le_neg hu.2)

/-- Ordinary centroid existence for the entire section follows from the actual local-body theorem. -/
theorem NormalizedSectionModel.fullSection_eventually_hasMoments {Φ : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (Φ ∘ A)) (F : E × ℝ → ℝ)
    (hside : ∀ᶠ p : E × ℝ in 𝓝 0, F p ≤ F 0 ↔ p.2 ≤ -Φ p.1)
    (hloc : ∀ U ∈ 𝓝 (0 : E × ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ u : E, F (u, -h) ≤ F 0 → (u, -h) ∈ U) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      MeasurableSet {u : E | F (u, -h) ≤ F 0} ∧
      0 < volume {u : E | F (u, -h) ≤ F 0} ∧
      volume {u : E | F (u, -h) ≤ F 0} < ⊤ ∧
      IntegrableOn (fun u : E => u) {u : E | F (u, -h) ≤ F 0} := by
  filter_upwards [m.fullSection_eventually_eq_local A F hside hloc,
    m.linearLocalSublevel_eventually_hasMoments A] with h he hm
  rwa [he]

/-- The limit now concerns the entire section, not merely a chosen local component. -/
theorem NormalizedSectionModel.fullSection_centroid_height_tendsto_trace
    {ι : Type*} [Fintype ι] [Nonempty ι] {Φ : E → ℝ}
    (A : E ≃L[ℝ] E) (m : NormalizedSectionModel (Φ ∘ A)) (F : E × ℝ → ℝ)
    (hΦ : ContDiffAt ℝ 3 Φ 0) (b : OrthonormalBasis ι ℝ E)
    (hside : ∀ᶠ p : E × ℝ in 𝓝 0, F p ≤ F 0 ↔ p.2 ≤ -Φ p.1)
    (hloc : ∀ U ∈ 𝓝 (0 : E × ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ u : E, F (u, -h) ≤ F 0 → (u, -h) ∈ U) :
    Tendsto (fun h : ℝ => h⁻¹ • (⨍ u in {u : E | F (u, -h) ≤ F 0}, u))
      (𝓝[>] 0) (𝓝 (A ((-1 / ((Fintype.card ι : ℝ) + 2)) •
        ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ (Φ ∘ A))) 0 (b i) (b j) (b j)) • b i))) := by
  apply (m.linearLocalSublevel_centroid_height_tendsto_trace A hΦ b).congr'
  filter_upwards [m.fullSection_eventually_eq_local A F hside hloc] with h he
  rw [he]

end YAND
