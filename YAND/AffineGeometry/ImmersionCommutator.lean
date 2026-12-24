import YAND.AffineGeometry.ChartPullback
import YAND.AffineGeometry.ManifoldFundamental

open Bundle FiberBundle IsManifold Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
theorem chartPullback_pushback (p : M) (V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    ((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy) (chartPullback (E := E) p V y) =
      V ((chartAt E p).symm y) := by
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
  change J (J.toContinuousLinearMap.inverse (V ((chartAt E p).symm y))) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact J.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chartPullback_ambient_derivative {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (p : M) (V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q) {y : E}
    (hy : y ∈ (chartAt E p).target)
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y)) (u : E) :
    fderiv ℝ (fun z => fderiv ℝ (X ∘ (chartAt E p).symm) z (chartPullback (E := E) p V z)) y u =
      mvfderiv 𝓘(ℝ, E) (immersionField X V) ((chartAt E p).symm y)
        (((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy) u) := by
  have he : (fun z => fderiv ℝ (X ∘ (chartAt E p).symm) z (chartPullback (E := E) p V z)) =ᶠ[𝓝 y]
      (immersionField X V ∘ (chartAt E p).symm) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact chartPullback_pushforward (hX.mdifferentiable (by simp)) p V hz
  rw [he.fderiv_eq, ← mvfderiv_eq_fderiv,
    mvfderiv_comp y (immersionField_mdifferentiableAt hX hV)
      ((mdifferentiable_chart (I := 𝓘(ℝ, E)) p).mdifferentiableAt_symm hy)]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ F] in
theorem immersionField_commutator {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X) {p : M}
    {U V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q}
    (hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle 𝓘(ℝ, E) M)) p)
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p) :
    mvfderiv 𝓘(ℝ, E) X p (VectorField.mlieBracket 𝓘(ℝ, E) U V p) =
      mvfderiv 𝓘(ℝ, E) (immersionField X V) p (U p) -
        mvfderiv 𝓘(ℝ, E) (immersionField X U) p (V p) := by
  let y := chartAt E p p
  have hy : y ∈ (chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have he : (chartAt E p).symm y = p := (chartAt E p).left_inv (mem_chart_source E p)
  have hu : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y) := by simpa only [he] using hU
  have hv : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y) := by simpa only [he] using hV
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hy
  have hf := ((hX ((chartAt E p).symm y)).comp y hc).contDiffAt
  have hh := VectorField.fderiv_apply_lieBracket hf (by simp)
    (chartPullback_differentiableAt p hy hv) (chartPullback_differentiableAt p hy hu)
  have hl : fderiv ℝ (X ∘ (chartAt E p).symm) y
      (VectorField.lieBracket ℝ (chartPullback (E := E) p U) (chartPullback (E := E) p V) y) =
      mvfderiv 𝓘(ℝ, E) X ((chartAt E p).symm y)
        (VectorField.mlieBracket 𝓘(ℝ, E) U V ((chartAt E p).symm y)) := by
    rw [manifold_chart_derivative (hX.mdifferentiable (by simp)) p y hy]
    exact congrArg (mvfderiv 𝓘(ℝ, E) X ((chartAt E p).symm y))
      (chartPullback_lieBracket p hy hu hv)
  rw [hl,
    chartPullback_ambient_derivative hX p V hy hv,
    chartPullback_ambient_derivative hX p U hy hu,
    chartPullback_pushback p U hy, chartPullback_pushback p V hy, he] at hh
  exact hh

end YAND
