import YAND.AffineGeometry.ImmersionCommutator
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

open Bundle FiberBundle IsManifold Set
open scoped Manifold ContDiff
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem manifoldInducedConnection_torsion_free {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) {p : M}
    {U V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q}
    (hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle 𝓘(ℝ, E) M)) p)
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p) :
    manifoldInducedConnection X t V p (U p) - manifoldInducedConnection X t U p (V p) =
      VectorField.mlieBracket 𝓘(ℝ, E) U V p := by
  have h := congrArg (t p).tangentProjection (immersionField_commutator hX hU hV)
  simpa [manifoldInducedConnection] using h.symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldFundamentalForm_symmetric {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (p : M) (u v : TangentSpace 𝓘(ℝ, E) p) :
    manifoldFundamentalForm hX t p u v = manifoldFundamentalForm hX t p v u := by
  let U := FiberBundle.extend E u
  let V := FiberBundle.extend E v
  have hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle 𝓘(ℝ, E) M)) p := mdifferentiableAt_extend ..
  have hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p := mdifferentiableAt_extend ..
  have h := congrArg (t p).conormal (immersionField_commutator hX hU hV)
  rw [(t p).conormal_tangent, map_sub,
    ← manifoldFundamentalForm_apply hX t hV (U p),
    ← manifoldFundamentalForm_apply hX t hU (V p)] at h
  simpa [U, V] using sub_eq_zero.mp h.symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldInducedConnection_torsion_eq_zero {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) (p : M) :
    (manifoldInducedConnection_isCovariantDerivative hX t).torsion p = 0 := by
  ext u v
  rw [IsCovariantDerivativeOn.torsion_apply_eq_extend]
  have h := manifoldInducedConnection_torsion_free hX t
    (mdifferentiableAt_extend (I := 𝓘(ℝ, E)) E u)
    (mdifferentiableAt_extend (I := 𝓘(ℝ, E)) E v)
  simpa using sub_eq_zero.mpr h

end YAND
