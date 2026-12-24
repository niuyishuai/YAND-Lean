import YAND.AffineGeometry.ImmersionCommutator

open Bundle FiberBundle IsManifold Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem manifoldFundamentalForm_chart {X : M → F}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 2 X)
    (t : ∀ q, AffineTransversal (mvfderiv 𝓘(ℝ, E) X q))
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) (u v : E) :
    let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
    manifoldFundamentalForm hX t ((chartAt E p).symm y) (J u) (J v) =
      fundamentalFormAt (manifoldChartTransversal (hX.mdifferentiable (by simp)) t p y hy) u v := by
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
  let V := FiberBundle.extend E (J v)
  have hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y) :=
    mdifferentiableAt_extend ..
  have hv : chartPullback (E := E) p V y = v := by
    have hp : J (chartPullback (E := E) p V y) = J v := by
      simpa only [V, FiberBundle.extend_apply_self] using chartPullback_pushback p V hy
    exact J.injective hp
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hy
  have hf := ((hX ((chartAt E p).symm y)).comp y hc).contDiffAt
  have hh := gauss_normal_coefficient
    (manifoldChartTransversal (hX.mdifferentiable (by simp)) t p y hy) hf
    (chartPullback_differentiableAt p hy hV) u
  rw [hv, chartPullback_ambient_derivative hX p V hy hV] at hh
  have ht := (t ((chartAt E p).symm y)).conormal_reparametrize
    (manifoldChartTransversal (hX.mdifferentiable (by simp)) t p y hy) J
    (manifold_chart_derivative (hX.mdifferentiable (by simp)) p y hy) rfl
  rw [ht, ← manifoldFundamentalForm_apply hX t hV] at hh
  simpa [V] using hh

end YAND
