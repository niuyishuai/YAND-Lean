import YAND.AffineGeometry.TangentNormalFrame
noncomputable section
open Filter Module Set Submodule
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem tendsto_negative_scale_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun h : ℝ => -q * h) (𝓝[>] 0) (𝓝[<] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun h : ℝ => -q * h) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hh

/-- The original ambient localization implies the full coordinate localization used by the moment theorem. -/
theorem SlicesLocalize.normalSection {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hloc : SlicesLocalize f z g) :
    ∀ U ∈ 𝓝 (0 : gradientTangentSpace g × ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ u : gradientTangentSpace g,
        tangentNormalFunction hg hb f z (u, -h) ≤ tangentNormalFunction hg hb f z 0 →
        (u, -h) ∈ U := by
  intro U hU
  let e := tangentNormalFrame hg hb
  let V : Set E := {x | e.symm (x - z) ∈ U}
  have hV : V ∈ 𝓝 z := by
    have hc : ContinuousAt (fun x : E => e.symm (x - z)) z := by fun_prop
    exact hc (by simpa using hU)
  have he := (tendsto_negative_scale_nhdsGT_zero (norm_pos_iff.mpr hg)).eventually (hloc V hV)
  filter_upwards [he] with h hh
  intro u hu
  have hx : z + e (u, -h) ∈ ambientSublevelSlice f z g (-‖g‖ * h) := by
    constructor
    · rw [add_sub_cancel_left, tangentNormalFrame_inner]
      ring
    · simpa [tangentNormalFunction, e] using hu
  have hv := hh hx
  simpa [V, e] using hv

end YAND
