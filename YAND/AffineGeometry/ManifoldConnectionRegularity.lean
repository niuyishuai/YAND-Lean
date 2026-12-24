import YAND.AffineGeometry.ManifoldStructureRegularity

open Bundle FiberBundle IsManifold Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem manifoldInducedConnection_inCoordinates (X ξ : M → F)
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q)
    (p q : M) (hq : q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E (TangentSpace 𝓘(ℝ, E))
      p q p q (manifoldInducedConnection X t V q) =
      (ContinuousLinearMap.fst ℝ E ℝ).comp ((manifoldFrameCoordinates (E := E) X ξ p q).inverse.comp
        (immersionCoordinates (E := E) (immersionField X V) p q)) := by
  ext u
  have hh := congrArg Prod.fst (manifoldFrameCoordinates_inverse_apply X ξ t ht p q hq
    (immersionCoordinates (E := E) (immersionField X V) p q u))
  simpa [ContinuousLinearMap.inCoordinates, manifoldInducedConnection, immersionCoordinates] using hh.symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldInducedConnection_smooth {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ)
    {V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q}
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q => (⟨q, manifoldInducedConnection X t V q⟩ : TotalSpace (E →L[ℝ] E)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q))) := by
  intro p
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  have h := (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E ℝ)).clm_comp
    ((manifoldFrameCoordinates_inverse_smooth t ht hX hξ p).clm_comp
      (immersionCoordinates_contMDiffAt ((immersionField_smooth hX hV) p) (m := ∞) (by simp)))
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)] with q hq
  exact manifoldInducedConnection_inCoordinates X ξ t ht V p q hq

theorem manifoldInducedConnection_isSmoothCovariantDerivative {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ) :
    ContMDiffCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace 𝓘(ℝ, E)) E ∞
      (manifoldInducedConnection X t) univ := by
  constructor
  intro V hV
  have hv : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) := by simpa [contMDiffOn_univ] using hV
  exact (manifoldInducedConnection_smooth t ht hX hξ hv).contMDiffOn

end YAND
