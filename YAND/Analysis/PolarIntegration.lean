import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Metric MeasureTheory
open scoped Topology

namespace YAND

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- General angular dependence in the standard Haar polar change of variables. -/
theorem integral_polar_product (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) :
    ∫ x, f x ∂μ =
      ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  calc
    _ = ∫ x : ({(0 : E)}ᶜ : Set E), f x ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = _ := by
      simpa only [Function.comp_def, ← homeomorphUnitSphereProd_symm_apply_coe,
        Homeomorph.symm_apply_apply] using
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => f ((p.2 : ℝ) • (p.1 : E)))

omit [NormedSpace ℝ F] in
/-- Integrability is preserved by the same actual polar change of variables. -/
theorem integrable_polar_product_iff (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) :
    Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      f ((p.2 : ℝ) • (p.1 : E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) ↔
      Integrable f μ := by
  have h := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (g := fun p => f ((p.2 : ℝ) • (p.1 : E))) (Homeomorph.measurableEmbedding _)
  simp only [Function.comp_def, ← homeomorphUnitSphereProd_symm_apply_coe,
    Homeomorph.symm_apply_apply] at h
  have hsub : Integrable f μ ↔
      Integrable (f ∘ Subtype.val) (μ.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) := by
    conv_lhs => rw [← restrict_compl_singleton (μ := μ) 0]
    rw [← IntegrableOn,
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  rw [hsub]
  simpa only [Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe] using h.symm

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- A positive radial cutoff turns the weighted ray measure into an interval integral. -/
theorem integral_volumeIoiPow_cutoff (k : ℕ) {R : ℝ} (hR : 0 ≤ R) (f : ℝ → F) :
    (∫ r : Ioi (0 : ℝ), (Iic R).indicator f r ∂Measure.volumeIoiPow k) =
      ∫ r in (0 : ℝ)..R, r ^ k • f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ k) • (Iic R).indicator f r)]
    rw [intervalIntegral.integral_of_le hR]
    calc
      _ = ∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun r => r ^ k • f r) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hrR : r ≤ R
        · simp [hrR, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _)]
        · simp [hrR]
      _ = _ := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have hset : Iic R ∩ Ioi (0 : ℝ) = Ioc 0 R := by
          ext r
          simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]
          exact and_comm
        rw [hset]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end YAND

