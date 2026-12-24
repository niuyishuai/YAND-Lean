import YAND.AffineGeometry.ManifoldDecomposition
import YAND.AffineGeometry.ParametricGerm
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open Bundle Set
open scoped Manifold ContDiff
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem manifold_chart_derivative {X : M → F}
    (hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) X) (p : M) (x : E)
    (hx : x ∈ (chartAt E p).target) :
    fderiv ℝ (X ∘ (chartAt E p).symm) x =
      (mvfderiv 𝓘(ℝ, E) X ((chartAt E p).symm x)).comp
        ((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hx).toContinuousLinearMap := by
  rw [← mvfderiv_eq_fderiv]
  exact mvfderiv_comp x (hX _) ((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).mdifferentiableAt_symm hx)

noncomputable def manifoldChartTransversal {X : M → F}
    (hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) :
    AffineTransversal (fderiv ℝ (X ∘ (chartAt E p).symm) x) :=
  ((t ((chartAt E p).symm x)).reparametrize
    ((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hx)).congrLinear
      (manifold_chart_derivative hX p x hx).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem manifoldChartTransversal_vector {X : M → F}
    (hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) :
    (manifoldChartTransversal hX t p x hx).vector = (t ((chartAt E p).symm x)).vector := rfl

set_option backward.isDefEq.respectTransparency false in
theorem manifoldShapeOperator_chart {X ξ : M → F}
    (hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) X)
    (hξ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) ξ)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) (u : E) :
    let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hx
    shapeOperatorAt (manifoldChartTransversal hX t p x hx) (ξ ∘ (chartAt E p).symm) u =
      J.symm (manifoldShapeOperator X ξ t ((chartAt E p).symm x) (J u)) := by
  dsimp only
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hx
  have hh := (t ((chartAt E p).symm x)).tangentProjection_reparametrize
    (manifoldChartTransversal hX t p x hx) J (manifold_chart_derivative hX p x hx) rfl
  simp only [shapeOperatorAt, manifoldShapeOperator, _root_.neg_apply,
    ContinuousLinearMap.comp_apply, map_neg]
  rw [manifold_chart_derivative hξ p x hx]
  exact congrArg Neg.neg (hh _)

set_option backward.isDefEq.respectTransparency false in
theorem manifoldTransversalConnection_chart {X ξ : M → F}
    (hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) X)
    (hξ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) ξ)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) (u : E) :
    let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hx
    transversalConnectionAt (manifoldChartTransversal hX t p x hx) (ξ ∘ (chartAt E p).symm) u =
      manifoldTransversalConnection X ξ t ((chartAt E p).symm x) (J u) := by
  dsimp only
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hx
  have hh := (t ((chartAt E p).symm x)).conormal_reparametrize
    (manifoldChartTransversal hX t p x hx) J (manifold_chart_derivative hX p x hx) rfl
  simp only [transversalConnectionAt, manifoldTransversalConnection, ContinuousLinearMap.comp_apply]
  rw [manifold_chart_derivative hξ p x hx]
  exact hh _

end YAND
