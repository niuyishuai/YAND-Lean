import YAND.AffineGeometry.ManifoldProjectionRegularity

open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem manifoldConormal_smooth {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] ℝ) ∞ (fun q => (t q).conormal) := by
  intro p
  have h := (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ E ℝ)).clm_comp
    (manifoldFrameCoordinates_inverse_smooth t ht hX hξ p)
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)] with q hq
  apply ContinuousLinearMap.ext
  intro w
  exact (congrArg Prod.snd (manifoldFrameCoordinates_inverse_apply X ξ t ht p q hq w)).symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldTransversalConnection_smooth {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q => (⟨q, manifoldTransversalConnection X ξ t q⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun q : M => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Bundle.Trivial M ℝ q))) := by
  intro p
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  have h := ((manifoldConormal_smooth t ht hX hξ) p).clm_comp
    (immersionCoordinates_contMDiffAt (hξ p) (m := ∞) (by simp))
  convert h using 1
  funext q
  apply ContinuousLinearMap.ext
  intro u
  simp [ContinuousLinearMap.inCoordinates, manifoldTransversalConnection, immersionCoordinates]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem immersionField_smooth {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (immersionField X V) := by
  exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp
    ((hX.contMDiff_tangentMap (m := ∞) (by simp)).comp hV)

end YAND
