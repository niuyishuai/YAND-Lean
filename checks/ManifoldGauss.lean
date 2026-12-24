import YAND
open Bundle
open scoped Manifold ContDiff
namespace ManifoldGaussValidation
attribute [local instance] YAND.tangentFiberNormedAddCommGroup YAND.tangentFiberNormedSpace
variable (E F M : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem gauss : YAND.Paper.GaussClaim E F M := YAND.Paper.gauss E F M

theorem standardTorsion (X : M → F) (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, YAND.AffineTransversal (mvfderiv 𝓘(ℝ, E) X p)) (p : M) :
    (YAND.manifoldInducedConnection_isCovariantDerivative hX t).torsion p = 0 :=
  YAND.manifoldInducedConnection_torsion_eq_zero hX t p

theorem symmetricActualNormalCoefficient (X : M → F)
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ p, YAND.AffineTransversal (mvfderiv 𝓘(ℝ, E) X p))
    (p : M) (u v : TangentSpace 𝓘(ℝ, E) p) :
    YAND.manifoldFundamentalForm hX t p u v = YAND.manifoldFundamentalForm hX t p v u :=
  YAND.manifoldFundamentalForm_symmetric hX t p u v

set_option backward.isDefEq.respectTransparency false in
theorem parabolaCoefficient :
    ∃ hX : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (fun x : ℝ => (x, x ^ 2)),
    ∃ t : ∀ p : ℝ, YAND.AffineTransversal (mvfderiv 𝓘(ℝ) (fun x : ℝ => (x, x ^ 2)) p),
      (∀ p, (t p).vector = (0, 1)) ∧
      ∀ p u v : ℝ, YAND.manifoldFundamentalForm hX t p u v = 2 * u * v := by
  let X : ℝ → ℝ × ℝ := fun x => (x, x ^ 2)
  have hX : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 2 X :=
    (contDiff_id.prodMk (contDiff_id.pow 2)).contMDiff
  have hd (p : ℝ) : mvfderiv 𝓘(ℝ) X p =
      YAND.graphTangent ((2 * p) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [mvfderiv_eq_fderiv]
    exact (YAND.hasFDerivAt_graph (by simpa using ((hasFDerivAt_id p).pow 2))).fderiv
  have hi : ∀ p, Function.Injective (mvfderiv 𝓘(ℝ) X p) := by
    intro p
    rw [hd]
    exact YAND.graphTangent_injective _
  have ht : ∀ p, (0, (1 : ℝ)) ∉ Set.range (mvfderiv 𝓘(ℝ) X p) := by
    intro p
    rw [hd]
    rintro ⟨u, hu⟩
    have h0 := congrArg Prod.fst hu
    change u = 0 at h0
    subst u
    simpa using congrArg Prod.snd hu
  let t := YAND.manifoldTransversal X (fun _ => (0, 1)) hi ht (by simp)
  have hv : ∀ p, (t p).vector = (0, 1) := fun _ => rfl
  refine ⟨hX, t, hv, ?_⟩
  intro p u v
  let V : ∀ q : ℝ, TangentSpace 𝓘(ℝ) q := fun _ => v
  have hV : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ) ℝ)) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (contDiffAt_const (c := v) (n := 1))).mdifferentiableAt (by simp)
  have he : YAND.immersionField X V = fun q : ℝ => (v, 2 * q * v) := by
    funext q
    change mvfderiv 𝓘(ℝ) X q v = _
    rw [hd]
    rfl
  have hf : HasDerivAt (fun q : ℝ => (v, 2 * q * v)) (0, 2 * v) p :=
    by simpa using (hasDerivAt_const p v).prodMk (((hasDerivAt_id p).const_mul 2).mul_const v)
  have hD : mvfderiv 𝓘(ℝ) (YAND.immersionField X V) p u = (0, 2 * u * v) := by
    rw [he, mvfderiv_eq_fderiv]
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L u) hf.hasFDerivAt.fderiv).trans (by
      change (u * 0, u * (2 * v)) = (0, 2 * u * v)
      congr 1 <;> ring)
  have hh := YAND.manifoldFundamentalForm_apply hX t hV u
  change YAND.manifoldFundamentalForm hX t p u v = _ at hh
  rw [hD] at hh
  rw [hh, show (0, 2 * u * v) = (2 * u * v) • (t p).vector by simp [hv, smul_eq_mul],
    map_smul, (t p).conormal_vector]
  simp
end ManifoldGaussValidation
#print axioms ManifoldGaussValidation.gauss
#print axioms ManifoldGaussValidation.standardTorsion
#print axioms ManifoldGaussValidation.symmetricActualNormalCoefficient
#print axioms ManifoldGaussValidation.parabolaCoefficient
