import YAND.AffineGeometry.ManifoldFrameRegularity

open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem manifoldFrameCoordinates_inverse_apply (X ξ : M → F)
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (p q : M) (hq : q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet) (w : F) :
    (manifoldFrameCoordinates (E := E) X ξ p q).inverse w =
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ q
        ((t q).tangentProjection w), (t q).conormal w) := by
  apply (manifoldFrameCoordinates_isInvertible X ξ t ht p q hq).inverse_apply_eq.mpr
  have hh := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_continuousLinearMapAt (R := ℝ)
    hq ((t q).tangentProjection w)
  change w = mvfderiv 𝓘(ℝ, E) X q
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ q
        ((t q).tangentProjection w))) + (t q).conormal w • ξ q
  rw [hh, ← ht q]
  exact ((t q).decomposition w).symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldShapeOperator_inCoordinates (X ξ : M → F)
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (p q : M) (hq : q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E (TangentSpace 𝓘(ℝ, E))
      p q p q (manifoldShapeOperator X ξ t q) =
      -(ContinuousLinearMap.fst ℝ E ℝ).comp
        ((manifoldFrameCoordinates (E := E) X ξ p q).inverse.comp (immersionCoordinates (E := E) ξ p q)) := by
  ext u
  have hh := congrArg Prod.fst (manifoldFrameCoordinates_inverse_apply X ξ t ht p q hq
    (immersionCoordinates (E := E) ξ p q u))
  simpa [ContinuousLinearMap.inCoordinates, manifoldShapeOperator, immersionCoordinates]
    using congrArg Neg.neg hh.symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldShapeOperator_smooth {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q => (⟨q, manifoldShapeOperator X ξ t q⟩ :
        TotalSpace (E →L[ℝ] E) (fun q : M => TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q))) := by
  intro p
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  have h := ((contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E ℝ)).clm_comp ((manifoldFrameCoordinates_inverse_smooth t ht hX hξ p).clm_comp
    (immersionCoordinates_contMDiffAt (hξ p) (m := ∞) (by simp)))).neg
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)] with q hq
  exact manifoldShapeOperator_inCoordinates X ξ t ht p q hq

end YAND
