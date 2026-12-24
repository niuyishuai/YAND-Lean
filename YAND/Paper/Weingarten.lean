import YAND.Paper.WeingartenClaims
import YAND.AffineGeometry.ManifoldStructureRegularity
open Bundle
open scoped Manifold ContDiff
namespace YAND.Paper
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable (E F M : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem weingarten : WeingartenClaim E F M := by
  intro X ξ hX hξ hi ht hdim
  let t := manifoldTransversal X ξ hi ht hdim
  have hv : ∀ p, (t p).vector = ξ p := fun _ => rfl
  refine ⟨manifoldShapeOperator X ξ t, manifoldTransversalConnection X ξ t,
    manifoldShapeOperator_smooth t hv hX hξ, manifoldTransversalConnection_smooth t hv hX hξ,
    manifold_weingarten X ξ t hv, ?_⟩
  intro S tau h
  constructor
  · funext p
    exact (manifold_weingarten_unique X ξ t hv p (S p) (tau p) (h p)).1
  · funext p
    exact (manifold_weingarten_unique X ξ t hv p (S p) (tau p) (h p)).2

end YAND.Paper
