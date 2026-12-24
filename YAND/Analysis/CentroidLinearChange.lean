import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace YAND
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive finite rescaling of the measure leaves the actual average unchanged. -/
theorem average_smul_measure {μ : Measure X} (f : X → E) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hct : c ≠ ⊤) : (⨍ x, f x ∂c • μ) = ⨍ x, f x ∂μ := by
  have hcR : c.toReal ≠ 0 := (ENNReal.toReal_pos hc hct).ne'
  rw [average_eq, average_eq, measureReal_ennreal_smul_apply, integral_smul_measure,
    smul_smul]
  congr 1
  field_simp

/-- Set averages obey measurable change of variables with the pushforward measure. -/
theorem setAverage_map_equiv (e : X ≃ᵐ Y) (μ : Measure X) (f : Y → E) (s : Set Y) :
    (⨍ y in s, f y ∂μ.map e) = ⨍ x in e ⁻¹' s, f (e x) ∂μ := by
  rw [setAverage_eq, setAverage_eq, setIntegral_map_equiv]
  congr 1
  simp only [measureReal_def, e.map_apply]

end YAND
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual average of a linear image equals the same map of the original average. -/
theorem setAverage_linearEquiv_image (A : E ≃L[ℝ] E) (μ : Measure E)
    [μ.IsAddHaarMeasure] (s : Set E) :
    (⨍ y in A '' s, y ∂μ) = A (⨍ x in s, x ∂μ) := by
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹|
  have hd : LinearMap.det A.toLinearMap ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hc : c ≠ 0 := by simp [c, hd]
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : μ.map A = c • μ := μ.map_linearMap_addHaar_eq_smul_addHaar hd
  have he := setAverage_map_equiv A.toHomeomorph.toMeasurableEquiv μ (fun x : E => x) (A '' s)
  change (⨍ y in A '' s, y ∂μ.map A) = ⨍ x in A ⁻¹' (A '' s), A x ∂μ at he
  rw [A.injective.preimage_image] at he
  rw [hm, Measure.restrict_smul, average_smul_measure _ hc hct] at he
  rw [he, setAverage_eq, setAverage_eq, A.integral_comp_comm, map_smul]

/-- A compact set with positive Haar volume retains actual centroid existence after the change. -/
theorem compact_linearEquiv_image_hasMoments (A : E ≃L[ℝ] E) (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} (hs : IsCompact s) (hp : 0 < μ s) :
    MeasurableSet (A '' s) ∧ 0 < μ (A '' s) ∧ μ (A '' s) < ⊤ ∧
      IntegrableOn (fun y : E => y) (A '' s) μ := by
  have hcompact := hs.image A.continuous
  refine ⟨hcompact.measurableSet, ?_, hcompact.measure_lt_top,
    continuous_id.continuousOn.integrableOn_compact hcompact⟩
  rw [μ.addHaar_image_continuousLinearEquiv]
  have hc : 0 < ENNReal.ofReal |LinearMap.det A.toLinearMap| :=
    ENNReal.ofReal_pos.mpr (abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero)
  exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hc.ne' hp.ne')

end YAND
