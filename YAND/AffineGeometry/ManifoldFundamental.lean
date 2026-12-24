import YAND.AffineGeometry.ManifoldDecomposition
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

open Bundle Set
open scoped Manifold ContDiff
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

noncomputable def manifoldNormalDerivative (X : M → F)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (p : M) : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
  (t p).conormal.comp (mvfderiv 𝓘(ℝ, E) (immersionField X V) p)

set_option backward.isDefEq.respectTransparency false in
theorem manifoldNormalDerivative_tensorial {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) (p : M) :
    TensorialAt 𝓘(ℝ, E) E (fun V => manifoldNormalDerivative X t V p) p := by
  constructor
  · intro a V ha hV
    have hpush : immersionField X (a • V) = a • immersionField X V := by
      funext q
      simp [immersionField]
    unfold manifoldNormalDerivative
    rw [hpush, mvfderiv_smul ha (immersionField_mdifferentiableAt hX hV)]
    ext u
    simp [immersionField]
  · intro V W hV hW
    have hpush : immersionField X (V + W) = immersionField X V + immersionField X W := by
      funext q
      simp [immersionField]
    unfold manifoldNormalDerivative
    rw [hpush, mvfderiv_add (immersionField_mdifferentiableAt hX hV)
      (immersionField_mdifferentiableAt hX hW)]
    ext u
    simp

/-- The genuine bilinear form on tangent fibres, obtained from normal projection of the derivative. -/
noncomputable def manifoldFundamentalForm {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) (p : M) :
    TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
  (TensorialAt.mkHom (fun V => manifoldNormalDerivative X t V p) p
    (manifoldNormalDerivative_tensorial hX t p)).flip

theorem manifoldFundamentalForm_apply {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) {p : M}
    {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p)
    (u : TangentSpace 𝓘(ℝ, E) p) :
    manifoldFundamentalForm hX t p u (V p) =
      (t p).conormal (mvfderiv 𝓘(ℝ, E) (immersionField X V) p u) := by
  exact congrArg (fun l : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ => l u)
    (TensorialAt.mkHom_apply (manifoldNormalDerivative_tensorial hX t p) hV)

theorem manifold_gauss {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) {p : M}
    {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p)
    (u : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (immersionField X V) p u =
      mvfderiv 𝓘(ℝ, E) X p (manifoldInducedConnection X t V p u) +
        manifoldFundamentalForm hX t p u (V p) • (t p).vector := by
  rw [manifoldFundamentalForm_apply hX t hV]
  exact ((t p).decomposition _).symm

end YAND
