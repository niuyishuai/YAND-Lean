import YAND.Analysis.CubicVectorMoments
import YAND.Analysis.NormalizedCentroidLimit
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Set Metric MeasureTheory Module
open scoped Topology ContDiff InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The actual normalized centroid limit, with the paper's precise dimension-plus-two trace. -/
theorem NormalizedSectionModel.centroid_scaled_tendsto_trace
    {f : E → ℝ} (m : NormalizedSectionModel f) (hf : ContDiffAt ℝ 3 f 0)
    (b : OrthonormalBasis ι ℝ E) :
    Tendsto (fun s : ℝ => s⁻¹ • (⨍ y in m.rescaledSublevel s, y)) (𝓝[>] 0)
      (𝓝 ((-1 / ((Fintype.card ι : ℝ) + 2)) •
        ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 (b i) (b j) (b j)) • b i)) := by
  have h := m.centroid_scaled_tendsto
  have hdim : finrank ℝ E = Fintype.card ι := finrank_eq_card_basis b.toBasis
  have hpoint (θ : sphere (0 : E) 1) :
      (Real.sqrt 2 ^ finrank ℝ E * (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3)) • (θ : E) =
        (-Real.sqrt 2 ^ finrank ℝ E / 3) •
          ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) • (θ : E)) := by
    rw [smul_smul]
    congr 1
    ring
  simp_rw [hpoint] at h
  rw [integral_smul, sphere_thirdFDeriv_vector_contraction b hf, m.volumeProfile_zero, hdim] at h
  have harea : (volume : Measure E).toSphere.real univ ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
      (measure_ne_top _ _)).ne'
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hpow : (Real.sqrt 2 ^ Fintype.card ι) ≠ 0 := by positivity
  have hn₂ : (Fintype.card ι : ℝ) + 2 ≠ 0 := by positivity
  convert h using 1
  congr 1
  simp only [smul_smul]
  congr 1
  field_simp

end YAND
