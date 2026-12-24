import YAND.AffineGeometry.ManifoldDecomposition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The ambient derivative expressed in a fixed tangent-bundle trivialization. -/
noncomputable def immersionCoordinates (X : M → F) (p q : M) : E →L[ℝ] F :=
  (mvfderiv 𝓘(ℝ, E) X q).comp ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem immersionCoordinates_contMDiffAt {X : M → F} {p : M} {n m : ℕ∞ω}
    (hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n X p) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] F) m (immersionCoordinates (E := E) X p) p := by
  have he : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) id X
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) X) p = immersionCoordinates (E := E) X p := by
    funext q
    apply ContinuousLinearMap.ext
    intro u
    simp [immersionCoordinates, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      mvfderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel]
    rfl
  rw [← he]
  exact hX.mfderiv_const hmn

/-- The full, nonorthogonal transversal frame in the same fixed trivialization. -/
noncomputable def manifoldFrameCoordinates (X ξ : M → F) (p q : M) : E × ℝ →L[ℝ] F :=
  (immersionCoordinates (E := E) X p q).comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (ξ q)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem manifoldFrameCoordinates_contMDiffAt {X ξ : M → F} {p : M} {n m : ℕ∞ω}
    (hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n X p)
    (hξ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) m ξ p) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (E × ℝ) →L[ℝ] F) m (manifoldFrameCoordinates (E := E) X ξ p) p := by
  exact ((immersionCoordinates_contMDiffAt hX hmn).clm_comp contMDiffAt_const).add
    (((ContinuousLinearMap.smulRightL ℝ (E × ℝ) F (ContinuousLinearMap.snd ℝ E ℝ)).contMDiffAt).comp p hξ)

set_option backward.isDefEq.respectTransparency false in
theorem manifoldFrameCoordinates_isInvertible (X ξ : M → F)
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (p q : M) (hq : q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet) :
    (manifoldFrameCoordinates (E := E) X ξ p q).IsInvertible := by
  let J := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ q hq
  let A := (J.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (t q).equiv
  have he : manifoldFrameCoordinates (E := E) X ξ p q = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    simp [manifoldFrameCoordinates, immersionCoordinates, A, J, ht q,
      Trivialization.symmL_apply _ hq]
  rw [he]
  exact ContinuousLinearMap.isInvertible_equiv

theorem manifoldFrameCoordinates_inverse_smooth {X ξ : M → F}
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q)) (ht : ∀ q, (t q).vector = ξ q)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X)
    (hξ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ) (p : M) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] (E × ℝ)) ∞
      (fun q => (manifoldFrameCoordinates (E := E) X ξ p q).inverse) p := by
  have hi := manifoldFrameCoordinates_isInvertible X ξ t ht p p
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)
  exact hi.contDiffAt_map_inverse.contMDiffAt.comp p
    (manifoldFrameCoordinates_contMDiffAt (hX p) (hξ p) (by simp))

end YAND
