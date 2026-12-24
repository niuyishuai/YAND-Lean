import YAND.AffineGeometry.SliceLocalization
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open Filter Module Set Submodule MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_negative_div_nhdsLT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun C : ℝ => -C / q) (𝓝[<] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun C : ℝ => -C / q) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with C hC
    exact div_pos (neg_pos.mpr hC) hq

/-- Ordinary centroid existence in normal coordinates gives existence for the original full slices. -/
theorem sliceHasCentroid_of_normalSection {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (f : E → ℝ) (z : E)
    (hm : ∀ᶠ h : ℝ in 𝓝[>] 0,
      let s := {u : gradientTangentSpace g | tangentNormalFunction hg hb f z (u, -h) ≤
        tangentNormalFunction hg hb f z 0}
      MeasurableSet s ∧ 0 < volume s ∧ volume s < ⊤ ∧ IntegrableOn (fun u => u) s) :
    ∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid f z g C := by
  filter_upwards [(tendsto_negative_div_nhdsLT_zero (norm_pos_iff.mpr hg)).eventually hm] with C hC
  have he : -‖g‖ * (-C / ‖g‖) = C := by field_simp
  have hs := tangentSublevelSlice_eq_normalSection hg hb f z (-C / ‖g‖)
  rw [he] at hs
  simpa only [SliceHasCentroid, hs] using hC

/-- Transport the true full-section limit back to the manuscript parameter C<0 and ambient point z. -/
theorem sliceCentroid_tendsto_of_normalSection {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (f : E → ℝ) (z : E)
    (v : gradientTangentSpace g)
    (hv : Tendsto (fun h : ℝ => h⁻¹ •
      (⨍ u in {u : gradientTangentSpace g | tangentNormalFunction hg hb f z (u, -h) ≤
        tangentNormalFunction hg hb f z 0}, u)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun C : ℝ => (-C)⁻¹ • (sliceCentroid f z g C - z)) (𝓝[<] 0)
      (𝓝 (‖g‖⁻¹ • ((v : E) - ‖g‖⁻¹ • g))) := by
  have ht := hv.comp (tendsto_negative_div_nhdsLT_zero (norm_pos_iff.mpr hg))
  have ha := (gradientTangentSpace g).subtypeL.continuous.tendsto v |>.comp ht
  have hlimit := (tendsto_const_nhds (x := ‖g‖⁻¹)).smul
    (ha.sub (tendsto_const_nhds (x := ‖g‖⁻¹ • g)))
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with C hC
  have hc : C ≠ 0 := ne_of_lt hC
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have he : -‖g‖ * (-C / ‖g‖) = C := by field_simp
  have hs := tangentSublevelSlice_eq_normalSection hg hb f z (-C / ‖g‖)
  rw [he] at hs
  simp only [sliceCentroid, hs, Function.comp_apply]
  let w : gradientTangentSpace g :=
    ⨍ u in {u : gradientTangentSpace g | tangentNormalFunction hg hb f z (u, -(-C / ‖g‖)) ≤
      tangentNormalFunction hg hb f z 0}, u
  symm
  change (-C)⁻¹ • (z + sliceNormalOffset g C + (w : E) - z) =
    ‖g‖⁻¹ • (((-C / ‖g‖)⁻¹ • w : gradientTangentSpace g).val - ‖g‖⁻¹ • g)
  rw [show z + sliceNormalOffset g C + (w : E) - z = sliceNormalOffset g C + (w : E) by abel]
  simp only [sliceNormalOffset, smul_add, Submodule.coe_smul, smul_sub, smul_smul]
  have h1 : (-C)⁻¹ * (C / ‖g‖ ^ 2) = -(‖g‖⁻¹ * ‖g‖⁻¹) := by field_simp
  have h2 : ‖g‖⁻¹ * (-C / ‖g‖)⁻¹ = (-C)⁻¹ := by field_simp
  rw [h1, h2, neg_smul]
  abel

end YAND
