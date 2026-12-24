import YAND.AffineGeometry.TangentFiber
import YAND.AffineGeometry.ParametricConnection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

open Bundle Set
open scoped Manifold ContDiff
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual direct-sum frame of a manifold immersion and a given transversal. -/
noncomputable def manifoldTransversal (X ξ : M → F)
    (hX : ∀ p, Function.Injective (mvfderiv 𝓘(ℝ, E) X p))
    (hξ : ∀ p, ξ p ∉ Set.range (mvfderiv 𝓘(ℝ, E) X p))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) (p : M) :
    AffineTransversal (mvfderiv 𝓘(ℝ, E) X p) :=
  AffineTransversal.ofCodimensionOne _ (hX p) (ξ p) (hξ p) (by rw [(VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) p).finrank_eq]; exact hdim)

/-- The actual ambient field obtained by differentiating the immersion on a tangent section. -/
noncomputable def immersionField (X : M → F) (V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) : M → F :=
  fun p => mvfderiv 𝓘(ℝ, E) X p (V p)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem immersionField_mdifferentiableAt {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p} {p : M}
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (immersionField X V) p := by
  have hT := hX.contMDiff_tangentMap (m := 1) (by norm_num)
  exact ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := 1)).mdifferentiableAt (by simp)).comp p
    ((hT.mdifferentiableAt (by simp)).comp p hV)

noncomputable def manifoldInducedConnection (X : M → F)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (p : M) :
    TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p :=
  (t p).tangentProjection.comp (mvfderiv 𝓘(ℝ, E) (immersionField X V) p)

noncomputable def manifoldShapeOperator (X ξ : M → F)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) (p : M) :
    TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p :=
  -(t p).tangentProjection.comp (mvfderiv 𝓘(ℝ, E) ξ p)

noncomputable def manifoldTransversalConnection (X ξ : M → F)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) (p : M) :
    TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
  (t p).conormal.comp (mvfderiv 𝓘(ℝ, E) ξ p)

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem manifold_weingarten (X ξ : M → F)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (ht : ∀ p, (t p).vector = ξ p) (p : M) (u : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) ξ p u =
      -mvfderiv 𝓘(ℝ, E) X p (manifoldShapeOperator X ξ t p u) +
        manifoldTransversalConnection X ξ t p u • ξ p := by
  simpa only [manifoldShapeOperator, manifoldTransversalConnection, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, map_neg, neg_neg, ht p] using
    ((t p).decomposition (mvfderiv 𝓘(ℝ, E) ξ p u)).symm

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem manifold_weingarten_unique (X ξ : M → F)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (ht : ∀ p, (t p).vector = ξ p) (p : M)
    (S : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p)
    (tau : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ)
    (h : ∀ u, mvfderiv 𝓘(ℝ, E) ξ p u = -mvfderiv 𝓘(ℝ, E) X p (S u) + tau u • ξ p) :
    S = manifoldShapeOperator X ξ t p ∧ tau = manifoldTransversalConnection X ξ t p := by
  constructor
  · ext u
    have hh := congrArg (t p).tangentProjection (h u)
    rw [← ht p] at hh
    simpa only [map_add, map_neg, map_smul, AffineTransversal.tangentProjection_tangent,
      AffineTransversal.tangentProjection_vector, smul_zero, add_zero, neg_neg,
      manifoldShapeOperator, _root_.neg_apply, ContinuousLinearMap.comp_apply] using congrArg Neg.neg hh.symm
  · ext u
    have hh := congrArg (t p).conormal (h u)
    rw [← ht p] at hh
    simpa only [map_add, map_neg, map_smul, AffineTransversal.conormal_tangent,
      AffineTransversal.conormal_vector, neg_zero, smul_eq_mul, mul_one, zero_add,
      manifoldTransversalConnection, ContinuousLinearMap.comp_apply] using hh.symm

set_option backward.isDefEq.respectTransparency false in
theorem manifoldInducedConnection_isCovariantDerivative {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) :
    IsCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace 𝓘(ℝ, E)) E
      (manifoldInducedConnection X t) univ := by
  constructor
  · intro V W p hV hW _
    have hpush : immersionField X (V + W) = immersionField X V + immersionField X W := by
      funext q
      simp [immersionField]
    unfold manifoldInducedConnection
    rw [hpush, mvfderiv_add (immersionField_mdifferentiableAt hX hV)
      (immersionField_mdifferentiableAt hX hW)]
    ext u
    simp
  · intro V a p hV ha _
    have hpush : immersionField X (a • V) = a • immersionField X V := by
      funext q
      simp [immersionField]
    unfold manifoldInducedConnection
    rw [hpush, mvfderiv_smul ha (immersionField_mdifferentiableAt hX hV)]
    ext u
    simp [immersionField]

end YAND
