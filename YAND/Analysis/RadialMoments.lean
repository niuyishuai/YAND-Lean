import YAND.Analysis.PolarIntegration
import YAND.Analysis.RadialBody
noncomputable section
open Set Metric MeasureTheory
open scoped Topology

namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Actual integration on a compact body with a continuous positive radial boundary. -/
theorem integral_radialBody (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : sphere (0 : E) 1 → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ)
    (f : E → F) (hf : ContinuousOn f (radialBody R)) :
    ∫ x in radialBody R, f x ∂μ =
      ∫ θ : sphere (0 : E) 1, (∫ r in (0 : ℝ)..R θ,
        r ^ (Module.finrank ℝ E - 1) • f (r • (θ : E))) ∂μ.toSphere := by
  have hs := (isCompact_radialBody hR).measurableSet
  have hi : Integrable ((radialBody R).indicator f) μ :=
    (integrable_indicator_iff hs).2 (hf.integrableOn_compact (isCompact_radialBody hR))
  have hp := (integrable_polar_product_iff μ ((radialBody R).indicator f)).2 hi
  rw [← integral_indicator hs, integral_polar_product μ, integral_prod _ hp]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θ
  have heq : (fun r : Ioi (0 : ℝ) => (radialBody R).indicator f ((r : ℝ) • (θ : E))) =
      (fun r : Ioi (0 : ℝ) => (Iic (R θ)).indicator (fun t => f (t • (θ : E))) r) := by
    funext r
    by_cases hr : (r : ℝ) ≤ R θ
    · simp [Set.indicator, (smul_mem_radialBody_iff hpos θ r.property).2 hr, hr]
    · have hnot := mt (smul_mem_radialBody_iff hpos θ r.property).1 hr
      simp [Set.indicator, hnot, hr]
  change (∫ r : Ioi (0 : ℝ), (radialBody R).indicator f ((r : ℝ) • (θ : E))
    ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) = _
  rw [heq, integral_volumeIoiPow_cutoff _ (hpos θ).le]

/-- The real-valued volume is the genuine angular moment of the radial boundary. -/
theorem radialBody_volumeReal (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : sphere (0 : E) 1 → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    μ.real (radialBody R) =
      ∫ θ : sphere (0 : E) 1, (R θ) ^ Module.finrank ℝ E / Module.finrank ℝ E ∂μ.toSphere := by
  calc
    _ = ∫ _x in radialBody R, (1 : ℝ) ∂μ := by simp
    _ = _ := by
      rw [integral_radialBody μ hR hpos (fun _ => (1 : ℝ)) continuousOn_const]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro θ
      simp only [smul_eq_mul, mul_one, integral_pow, Nat.sub_add_cancel Module.finrank_pos]
      rw [zero_pow Module.finrank_pos.ne', sub_zero, ← Nat.cast_one (R := ℝ),
        ← Nat.cast_add, Nat.sub_add_cancel Module.finrank_pos]

/-- The actual vector-valued first moment of a radial body. -/
theorem radialBody_firstMoment (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : sphere (0 : E) 1 → ℝ} (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    ∫ x in radialBody R, x ∂μ =
      ∫ θ : sphere (0 : E) 1,
        ((R θ) ^ (Module.finrank ℝ E + 1) / (Module.finrank ℝ E + 1)) • (θ : E) ∂μ.toSphere := by
  rw [integral_radialBody μ hR hpos (fun x : E => x) continuousOn_id]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θ
  simp only [smul_smul, ← pow_succ,
    Nat.sub_add_cancel Module.finrank_pos, intervalIntegral.integral_smul_const,
    integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

end YAND

