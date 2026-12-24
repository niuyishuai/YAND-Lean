import YAND.Analysis.RadialMoments
import YAND.Analysis.NormalizedSection

noncomputable section
open Set Metric MeasureTheory
open scoped Topology

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- The actual rescaled local sublevel set, before any moment formula is applied. -/
def NormalizedSectionModel.rescaledSublevel {f : E → ℝ} (m : NormalizedSectionModel f) (s : ℝ) : Set E :=
  {y | ‖s • y‖ < m.ballRadius ∧ f (s • y) ≤ s ^ 2}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- The constructed radius is continuous in all unit directions at fixed small scale. -/
theorem NormalizedSectionModel.continuous_radius {f : E → ℝ} (m : NormalizedSectionModel f)
    {s : ℝ} (hs : |s| < m.scaleRadius) :
    Continuous (fun θ : sphere (0 : E) 1 => m.radius (s, (θ : E))) := by
  exact m.radius_contDiff.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun θ => m.strip_subset s hs θ (by simp))

omit [FiniteDimensional ℝ E] in
/-- The full actual local sublevel set equals the compact radial body, including zero. -/
theorem NormalizedSectionModel.section_eq_radialBody {f : E → ℝ} (m : NormalizedSectionModel f)
    {s : ℝ} (hs : 0 < s) (hsδ : s < m.scaleRadius) :
    m.rescaledSublevel s = radialBody (fun θ : sphere (0 : E) 1 => m.radius (s, (θ : E))) := by
  have hsabs : |s| < m.scaleRadius := by simpa only [abs_of_pos hs] using hsδ
  have hpos (θ : sphere (0 : E) 1) : 0 < m.radius (s, (θ : E)) :=
    lt_trans zero_lt_one (m.radius_bounds s hsabs θ (by simp)).1
  ext x
  by_cases hx : x = 0
  · subst x
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let θ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
    have hsection : (0 : E) ∈ m.rescaledSublevel s := by
      simpa only [NormalizedSectionModel.rescaledSublevel, mem_ofPred_eq, zero_smul] using
        (m.radial_membership s hs hsδ θ (by simp) 0 le_rfl).2 (hpos θ).le
    exact iff_of_true hsection (zero_mem_radialBody _ θ)
  · let θ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hrep : ‖x‖ • (θ : E) = x := by
      simp only [θ, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    rw [← hrep]
    exact (m.radial_membership s hs hsδ θ (by simp) ‖x‖ hnorm.le).trans
      (smul_mem_radialBody_iff hpos θ hnorm).symm

variable [MeasurableSpace E] [BorelSpace E]

/-- The actual normalized section has positive finite volume and an integrable identity map. -/
theorem NormalizedSectionModel.section_hasMoments {f : E → ℝ} (m : NormalizedSectionModel f)
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} (hs : 0 < s) (hsδ : s < m.scaleRadius) :
    MeasurableSet (m.rescaledSublevel s) ∧ 0 < μ (m.rescaledSublevel s) ∧
      μ (m.rescaledSublevel s) < ⊤ ∧ IntegrableOn (fun x : E => x) (m.rescaledSublevel s) μ := by
  rw [m.section_eq_radialBody hs hsδ]
  have hsabs : |s| < m.scaleRadius := by simpa only [abs_of_pos hs] using hsδ
  have hc := isCompact_radialBody (m.continuous_radius hsabs)
  have hpos (θ : sphere (0 : E) 1) : 0 < m.radius (s, (θ : E)) :=
    lt_trans zero_lt_one (m.radius_bounds s hsabs θ (by simp)).1
  have hball := closedBall_subset_radialBody hpos
    (fun θ => (m.radius_bounds s hsabs θ (by simp)).1.le)
  refine ⟨hc.measurableSet, ?_, hc.measure_lt_top, continuousOn_id.integrableOn_compact hc⟩
  exact (measure_ball_pos μ (0 : E) zero_lt_one).trans_le
    (measure_mono (ball_subset_closedBall.trans hball))

end YAND

