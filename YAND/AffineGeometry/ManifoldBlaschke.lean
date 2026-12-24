import YAND.AffineGeometry.BlaschkeAtlas
import YAND.AffineGeometry.ParametricGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open Filter
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]

/-- Compatibility of the chosen smooth charts with one fixed orientation. -/
def HasPositiveChartTransitions : Prop :=
  ∀ p q : M, ∀ x ∈ ((chartAt (ι → ℝ) q).symm.trans (chartAt (ι → ℝ) p)).source,
    0 < (LinearMap.toMatrix' (fderiv ℝ
      ((chartAt (ι → ℝ) q).symm.trans (chartAt (ι → ℝ) p)) x).toLinearMap).det

/-- Nondegeneracy of the actual immersion in each chosen chart. -/
def IsChartNondegenerateImmersion (X : M → ((ι ⊕ Unit) → ℝ)) : Prop :=
  ∀ p : M, ∀ x ∈ (chartAt (ι → ℝ) p).target,
    ∃ t : AffineTransversal (fderiv ℝ (X ∘ (chartAt (ι → ℝ) p).symm) x),
      IsUnit (parametricFundamentalMatrix t).det

/-- The geometric Blaschke conditions for a field along a manifold immersion. -/
def IsManifoldBlaschkeField (X ξ : M → ((ι ⊕ Unit) → ℝ)) : Prop :=
  ∀ p : M, IsParametricBlaschkeFieldOn (X ∘ (chartAt (ι → ℝ) p).symm)
    (chartAt (ι → ℝ) p).target (ξ ∘ (chartAt (ι → ℝ) p).symm)

variable [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem IsChartNondegenerateImmersion.injective_mfderiv
    {X : M → ((ι ⊕ Unit) → ℝ)} (hnd : IsChartNondegenerateImmersion X)
    (hX : MDifferentiable 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X) (m : M) :
    Function.Injective (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X m) := by
  let c := chartAt (ι → ℝ) m
  have hm : c m ∈ c.target := c.map_source (mem_chart_source _ m)
  have hc := mdifferentiable_chart (I := 𝓘(ℝ, ι → ℝ)) m
  obtain ⟨t, _⟩ := hnd m (c m) hm
  have hcomp : fderiv ℝ (X ∘ c.symm) (c m) =
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X m).comp
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) c.symm (c m)) := by
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp _ (hX _) (hc.mdifferentiableAt_symm hm), c.left_inv (mem_chart_source _ m)]
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) c.symm (c m)) :=
    hc.symm.mfderiv_surjective hm
  intro u v huv
  obtain ⟨u', hu⟩ := hsurj u
  obtain ⟨v', hv⟩ := hsurj v
  have hEq : fderiv ℝ (X ∘ c.symm) (c m) u' = fderiv ℝ (X ∘ c.symm) (c m) v' := by
    rw [hcomp]
    change (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X m)
      ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) c.symm (c m)) u') =
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X m)
      ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) c.symm (c m)) v')
    rw [hu, hv]
    exact huv
  have h := congrArg (fun z =>
    ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) c.symm (c m)) z : ι → ℝ))
    (t.tangent_injective hEq)
  exact Eq.trans (α := ι → ℝ) hu.symm (Eq.trans (α := ι → ℝ) h hv)

omit [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] in
theorem IsManifoldBlaschkeField.isChartNondegenerateImmersion
    {X ξ : M → ((ι ⊕ Unit) → ℝ)} (hξ : IsManifoldBlaschkeField X ξ) :
    IsChartNondegenerateImmersion X := by
  intro p x hx
  obtain ⟨_, t, _, hp, hv, _⟩ := hξ p x hx
  refine ⟨t, isUnit_iff_ne_zero.mpr ?_⟩
  intro hzero
  rw [hv, hzero, abs_zero, Real.sqrt_zero] at hp
  exact lt_irrefl 0 hp

theorem IsManifoldBlaschkeField.unique
    {X ξ ζ : M → ((ι ⊕ Unit) → ℝ)}
    (hξ : IsManifoldBlaschkeField X ξ) (hζ : IsManifoldBlaschkeField X ζ)
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) 2 X) : ξ = ζ := by
  funext m
  have hcX : ContDiffOn ℝ 2 (X ∘ (chartAt (ι → ℝ) m).symm) (chartAt (ι → ℝ) m).target :=
    contMDiffOn_iff_contDiffOn.mp (hX.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ι → ℝ)) (x := m)))
  have he := (hξ m).unique (hζ m) (chartAt (ι → ℝ) m).open_target hcX
    ((chartAt (ι → ℝ) m).map_source (mem_chart_source _ m))
  simpa only [Function.comp_apply,
    (chartAt (ι → ℝ) m).left_inv (mem_chart_source _ m)] using he

omit [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] in
theorem IsManifoldBlaschkeField.ambientAffine
    {X ξ : M → ((ι ⊕ Unit) → ℝ)} (hξ : IsManifoldBlaschkeField X ξ)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1) :
    IsManifoldBlaschkeField (fun m => A (X m) + b) (fun m => A (ξ m)) :=
  fun p => (hξ p).ambientAffine A b hA

theorem manifoldBlaschke_ambientAffine_unique
    {X ξ ζ : M → ((ι ⊕ Unit) → ℝ)}
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) 2 X)
    (hξ : IsManifoldBlaschkeField X ξ)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1)
    (hζ : IsManifoldBlaschkeField (fun m => A (X m) + b) ζ) : ζ = fun m => A (ξ m) := by
  apply hζ.unique (hξ.ambientAffine A b hA)
  exact (A.contDiff.contMDiff.comp hX).add contMDiff_const

/-- Local geometric normals glue to a unique smooth field on the actual manifold. -/
theorem manifoldBlaschke_existsUnique
    {X : M → ((ι ⊕ Unit) → ℝ)}
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ X)
    (hor : HasPositiveChartTransitions (ι := ι) (M := M))
    (hnd : IsChartNondegenerateImmersion X) :
    ∃ ξ : M → ((ι ⊕ Unit) → ℝ),
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ ξ ∧
      IsManifoldBlaschkeField X ξ ∧
      ∀ ζ, IsManifoldBlaschkeField X ζ → ζ = ξ := by
  classical
  let c := fun p : M => chartAt (ι → ℝ) p
  have hcX : ∀ p : M, ContDiffOn ℝ ∞ (X ∘ (c p).symm) (c p).target := by
    intro p
    exact contMDiffOn_iff_contDiffOn.mp (hX.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ι → ℝ)) (x := p)))
  choose η hηsmooth hηgeom hηuniq using fun p : M =>
    parametricBlaschke_global_existsUniqueOn (c p).open_target (hcX p) (hnd p)
  let ξ : M → ((ι ⊕ Unit) → ℝ) := fun m => η m (c m m)
  have hlocal : ∀ p : M, Set.EqOn (ξ ∘ (c p).symm) (η p) (c p).target := by
    intro p z hz
    let m := (c p).symm z
    have ha := blaschkeField_manifoldChart_agreement (hX.of_le (by simp)) (c p) (c m)
      (chart_mem_atlas _ p) (chart_mem_atlas _ m) (hηgeom p) (hηgeom m)
      (hor p m) ((c p).map_target hz) (mem_chart_source _ m)
    simpa [ξ, m, (c p).right_inv hz] using ha
  have hg : IsManifoldBlaschkeField X ξ := fun p =>
    (hηgeom p).congr (c p).open_target (hlocal p).symm
  refine ⟨ξ, ?_, hg, ?_⟩
  · intro m
    have hm : c m m ∈ (c m).target := (c m).map_source (mem_chart_source _ m)
    have hs := ((hηsmooth m).contDiffAt ((c m).open_target.mem_nhds hm)).contMDiffAt
    have hp := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ι → ℝ)) (n := ∞) m)
      (mem_chart_source (ι → ℝ) m)
    have he : ξ =ᶠ[𝓝 m] (η m ∘ c m) := by
      filter_upwards [(c m).open_source.mem_nhds (mem_chart_source _ m)] with z hz
      have hz' := hlocal m ((c m).map_source hz)
      simpa only [Function.comp_apply, (c m).left_inv hz] using hz'
    exact (hs.comp m hp).congr_of_eventuallyEq he
  · intro ζ hζ
    funext m
    have ha := hηuniq m (ζ ∘ (c m).symm) (hζ m)
      ((c m).map_source (mem_chart_source _ m))
    simpa [ξ, Function.comp_def, (c m).left_inv (mem_chart_source _ m)] using ha

end YAND
