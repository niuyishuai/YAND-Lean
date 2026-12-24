import YAND
open Bundle
open scoped Manifold ContDiff
namespace ManifoldStructuresValidation
attribute [local instance] YAND.tangentFiberNormedAddCommGroup YAND.tangentFiberNormedSpace
variable (E F M : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem weingarten : YAND.Paper.WeingartenClaim E F M :=
  YAND.Paper.weingarten E F M

theorem standardConnection (X : M → F) (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, YAND.AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) :
    IsCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace 𝓘(ℝ, E)) E
      (YAND.manifoldInducedConnection X t) Set.univ :=
  YAND.manifoldInducedConnection_isCovariantDerivative hX t

theorem actualNormalDerivative (X : M → F) (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, YAND.AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (p : M)
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p) (u : TangentSpace 𝓘(ℝ, E) p) :
    YAND.manifoldFundamentalForm hX t p u (V p) =
      (t p).conormal (mvfderiv 𝓘(ℝ, E) (YAND.immersionField X V) p u) :=
  YAND.manifoldFundamentalForm_apply hX t hV u

set_option backward.isDefEq.respectTransparency false in
theorem tiltedTransversal :
    ∃ t : ∀ p : ℝ, YAND.AffineTransversal
        (mvfderiv 𝓘(ℝ) (fun x : ℝ => (x, (0 : ℝ))) p),
      (∀ p, (t p).vector = (p, 1)) ∧
      ∀ p, YAND.manifoldShapeOperator (fun x : ℝ => (x, (0 : ℝ)))
        (fun x : ℝ => (x, (1 : ℝ))) t p = -ContinuousLinearMap.id ℝ _ ∧
        YAND.manifoldTransversalConnection (fun x : ℝ => (x, (0 : ℝ)))
          (fun x : ℝ => (x, (1 : ℝ))) t p = 0 := by
  let X : ℝ → ℝ × ℝ := fun x => (x, 0)
  let ξ : ℝ → ℝ × ℝ := fun x => (x, 1)
  have hd (c p : ℝ) : mvfderiv 𝓘(ℝ) (fun x : ℝ => (x, c)) p =
      ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mvfderiv_eq_fderiv]
    have h : HasFDerivAt (fun x : ℝ => (x, c))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const c p)
    rw [h.fderiv]
    rfl
  have hi : ∀ p, Function.Injective (mvfderiv 𝓘(ℝ) X p) := by
    intro p
    rw [show mvfderiv 𝓘(ℝ) X p = ContinuousLinearMap.inl ℝ ℝ ℝ from hd 0 p]
    intro u v h
    exact congrArg Prod.fst h
  have ht : ∀ p, ξ p ∉ Set.range (mvfderiv 𝓘(ℝ) X p) := by
    intro p
    rw [show mvfderiv 𝓘(ℝ) X p = ContinuousLinearMap.inl ℝ ℝ ℝ from hd 0 p]
    rintro ⟨u, hu⟩
    have hh := congrArg Prod.snd hu
    change (0 : ℝ) = 1 at hh
    norm_num at hh
  let t := YAND.manifoldTransversal X ξ hi ht (by simp)
  have hv : ∀ p, (t p).vector = ξ p := fun _ => rfl
  refine ⟨t, hv, ?_⟩
  intro p
  have hh := YAND.manifold_weingarten_unique X ξ t hv p (-ContinuousLinearMap.id ℝ _) 0
    (fun u => by simp only [X, ξ, hd, _root_.neg_apply, ContinuousLinearMap.id_apply,
      map_neg, neg_neg, _root_.zero_apply, zero_smul, add_zero])
  exact ⟨hh.1.symm, hh.2.symm⟩

end ManifoldStructuresValidation
#print axioms ManifoldStructuresValidation.weingarten
#print axioms ManifoldStructuresValidation.standardConnection
#print axioms ManifoldStructuresValidation.actualNormalDerivative
#print axioms ManifoldStructuresValidation.tiltedTransversal
