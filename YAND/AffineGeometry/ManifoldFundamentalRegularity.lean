import YAND.AffineGeometry.ManifoldFundamentalChart
import YAND.AffineGeometry.ManifoldStructureRegularity

open Bundle FiberBundle IsManifold Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem manifoldFundamentalForm_inCoordinates {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q))
    (p q : M) (hq : q ∈ (chartAt E p).source) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) (E →L[ℝ] ℝ)
      (fun q : M => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Bundle.Trivial M ℝ q)
      p q p q (manifoldFundamentalForm hX t q) =
      (ContinuousLinearMap.compL ℝ E F ℝ (t q).conormal).comp
        (fderiv ℝ (fderiv ℝ (X ∘ (chartAt E p).symm)) (chartAt E p q)) := by
  have hqb : q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := hq
  have hy := (chartAt E p).map_source hq
  have he := (chartAt E p).left_inv hq
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
  have hJ : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q = J.toContinuousLinearMap := by
    have hh : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p q) := by
      simpa [extChartAt, mfld_simps] using
        (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hq)
    exact hh
  ext u v
  rw [inCoordinates_apply_eq₂ hqb hqb (by simp)]
  have hh := manifoldFundamentalForm_chart hX t p hy u v
  have hc := (t ((chartAt E p).symm (chartAt E p q))).conormal_reparametrize
    (manifoldChartTransversal (hX.mdifferentiable (by simp)) t p (chartAt E p q) hy) J
    (manifold_chart_derivative (hX.mdifferentiable (by simp)) p (chartAt E p q) hy) rfl
  simp only [fundamentalFormAt, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply] at hh
  rw [hc] at hh
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  have hflat (w : ℝ) : (trivializationAt ℝ (Bundle.Trivial M ℝ) p).linearMapAt ℝ q w = w := by
    change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ q w = w
    simp
  have hJu (w : E) : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm q w = J w := by
    rw [← Trivialization.symmL_apply (R := ℝ) _ hqb, hJ]
    rfl
  rw [hflat, hJu, hJu]
  convert! hh using 1
  · exact congrArg (fun r : M => manifoldFundamentalForm hX t r
      (show E from J u) (show E from J v)) he.symm
  · exact congrArg (fun r : M => (t r).conormal
      (fderiv ℝ (fderiv ℝ (X ∘ (chartAt E p).symm)) (chartAt E p q) u v)) he.symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldFundamentalForm_smooth {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q => (⟨q, manifoldFundamentalForm (hX.of_le (by simp)) t q⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q →L[ℝ]
            TangentSpace 𝓘(ℝ, E) q →L[ℝ] Bundle.Trivial M ℝ q))) := by
  intro p
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  have hy := (chartAt E p).map_source (mem_chart_source E p)
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm (chartAt E p p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hy
  have hf := ((hX _).comp (chartAt E p p) hc).contDiffAt
  have hd := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hc' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p) p :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source E p)
  have h := ((ContinuousLinearMap.compL ℝ E F ℝ).contMDiffAt.comp p
    ((manifoldConormal_smooth t ht hX hξ) p)).clm_comp
      (hd.contMDiffAt.comp p hc')
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
  exact manifoldFundamentalForm_inCoordinates (hX.of_le (by simp)) t p q hq

end YAND
