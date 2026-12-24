import YAND.Paper.GaussClaims
import YAND.AffineGeometry.ManifoldTorsion
import YAND.AffineGeometry.ManifoldConnectionRegularity
import YAND.AffineGeometry.ManifoldFundamentalRegularity
open Bundle
open scoped Manifold ContDiff
namespace YAND.Paper
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable (E F M : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem gauss : GaussClaim E F M := by
  intro X ξ hX hξ hi ht hdim
  let t := manifoldTransversal X ξ hi ht hdim
  have hv : ∀ p, (t p).vector = ξ p := fun _ => rfl
  have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X := hX.of_le (by simp)
  refine ⟨manifoldInducedConnection X t, manifoldFundamentalForm h2 t,
    manifoldInducedConnection_isCovariantDerivative h2 t,
    manifoldInducedConnection_isSmoothCovariantDerivative t hv hX hξ,
    manifoldFundamentalForm_smooth t hv hX hξ,
    manifoldFundamentalForm_symmetric h2 t, manifoldInducedConnection_torsion_eq_zero h2 t, ?_⟩
  intro p V hV u
  have hg := manifold_gauss h2 t hV u
  rw [hv p] at hg
  refine ⟨hg, ?_⟩
  intro a ha
  apply (t p).equiv.injective
  change mvfderiv 𝓘(ℝ, E) X p a.1 + a.2 • (t p).vector =
    mvfderiv 𝓘(ℝ, E) X p (manifoldInducedConnection X t V p u) +
      manifoldFundamentalForm h2 t p u (V p) • (t p).vector
  rw [hv p]
  exact ha.symm.trans hg

end YAND.Paper
