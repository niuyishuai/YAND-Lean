import YAND.AffineGeometry.NormalFrameTransition
import YAND.AffineGeometry.NormalAlignedLevelSet
import YAND.AffineGeometry.GraphCoordinateChange

open Filter Module
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Two actual level-set graphs in linearly related normal coordinates have the expected germ. -/
theorem implicitGraph_transition_germ
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {F G : (ι → ℝ) × ℝ → ℝ}
    {ψ χ : (ι → ℝ) → ℝ} (hF : ∀ u t, F (u, t) = G (J u, t))
    (hψ : ContinuousAt ψ 0) (h0 : ψ 0 = 0)
    (he : ∀ᶠ u in 𝓝 0, F (u, ψ u) = F 0)
    (hiff : ∀ᶠ y in 𝓝 0, G y = G 0 ↔ χ y.1 = y.2) : ψ =ᶠ[𝓝 0] χ ∘ J := by
  have hb : F 0 = G 0 := by
    change F (0, 0) = G (0, 0)
    simpa using hF 0 0
  have ht : Tendsto (fun u => (J u, ψ u)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u => (J u, ψ u)) 0 := J.continuousAt.prodMk hψ
    change Tendsto (fun u => (J u, ψ u)) (𝓝 0) (𝓝 (0, 0))
    simpa [h0] using hc.tendsto
  filter_upwards [he, ht.eventually hiff] with u hu hi
  exact (hi.mp ((hF u (ψ u)).symm.trans (hu.trans hb))).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual analytical representative is independent of the chosen normal-aligned orthonormal frame. -/
theorem levelAffineDirection_frame_independent
    {b c : OrthonormalBasis (ι ⊕ Unit) ℝ E} {f : E → ℝ} {z g : E}
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0)
    (hH : (gradientTangentHessian f z g).Nondegenerate)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) :
    orthonormalCoordinateFrame b (levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖) =
      orthonormalCoordinateFrame c (levelAffineDirection (normalCoordinateFunction c f z) 0 ‖g‖) := by
  let F := normalCoordinateFunction b f z
  let G := normalCoordinateFunction c f z
  let J := normalFrameTransition hg hb hc
  have hF := normalCoordinateFunction_contDiffAt (b := b) hf
  have hG := normalCoordinateFunction_contDiffAt (b := c) hf
  have hDF := (normalCoordinateFunction_hasFDerivAt hgrad hg hb).fderiv
  have hDG := (normalCoordinateFunction_hasFDerivAt hgrad hg hc).fderiv
  have hHF := (normalCoordinateFunction_tangent_nondegenerate (hf.of_le (by norm_num)) hg hb).1 hH
  have hHG := (normalCoordinateFunction_tangent_nondegenerate (hf.of_le (by norm_num)) hg hc).1 hH
  obtain ⟨ψ, hzψ, hψ, hDψ, heψ, _, hAψ, hnψ, _⟩ :=
    exists_normalAligned_graphAffineNormal hF (norm_pos_iff.mpr hg) hDF hHF
  obtain ⟨χ, hzχ, hχ, hDχ, _, hiχ, hAχ, hnχ, _⟩ :=
    exists_normalAligned_graphAffineNormal hG (norm_pos_iff.mpr hg) hDG hHG
  change fderiv ℝ ψ 0 = 0 at hDψ
  change fderiv ℝ χ 0 = 0 at hDχ
  have hFG (u : ι → ℝ) (t : ℝ) : F (u, t) = G (J u, t) := by
    change f (z + orthonormalCoordinateFrame b (u, t)) =
      f (z + orthonormalCoordinateFrame c (J u, t))
    rw [normalFrameTransition_frame hg hb hc]
  have he := implicitGraph_transition_germ J hFG hψ.continuousAt hzψ heψ hiχ
  have hJ := normalFrameTransition_abs_det hg hb hc
  have hn : graphAffineNormal ψ 0 = (J.symm (graphAffineNormal χ 0).1, (graphAffineNormal χ 0).2) := by
    rw [graphAffineNormal_congr_of_eventuallyEq he]
    simpa using graphAffineNormal_comp_volumePreserving (ψ := χ) (x := 0) J
      (by simpa using hχ) (by simpa using hAχ) hJ
  have ha : affineGraphScale (coordinateHessian ψ 0) = affineGraphScale (coordinateHessian χ 0) := by
    have h := congrArg Prod.snd hn
    simpa [graphAffineNormal, hDψ, hDχ] using h
  have hN : orthonormalCoordinateFrame b (graphAffineNormal ψ 0) =
      orthonormalCoordinateFrame c (graphAffineNormal χ 0) := by
    rw [hn, normalFrameTransition_frame hg hb hc]
    change orthonormalCoordinateFrame c (J (J.symm (graphAffineNormal χ 0).1), (graphAffineNormal χ 0).2) = _
    rw [J.apply_symm_apply]
  rw [← hnψ, ← hnχ, map_smul, map_smul]
  change -(affineGraphScale (coordinateHessian ψ 0))⁻¹ •
    orthonormalCoordinateFrame b (graphAffineNormal ψ 0) =
    -(affineGraphScale (coordinateHessian χ 0))⁻¹ •
    orthonormalCoordinateFrame c (graphAffineNormal χ 0)
  rw [ha, hN]

end YAND
