import YAND.AffineGeometry.ManifoldChartStructures
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-
Minimal fixed-toolchain adaptation of the chart-pullback route used in
DifferentialGeometry.Geometry.Connection.ChartFrame.ChartLieBracket,
commit 788efe97894474c032de6dfb1289d515f613d15a, Apache-2.0.
The original scalar commutator is generalized to ambient vector-valued maps.
All bundle and derivative interfaces here use the pinned Mathlib directly.
-/
open Bundle FiberBundle IsManifold Set Filter
open scoped Manifold ContDiff Topology
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The standard pullback of a tangent field by a chart inverse, viewed in the model space. -/
noncomputable def chartPullback (p : M) (V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q) : E → E :=
  fun y => NormedSpace.fromTangentSpace y
    (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm V y)

set_option backward.isDefEq.respectTransparency false in
theorem chartPullback_differentiableAt (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    {V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q}
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y)) :
    DifferentiableAt ℝ (chartPullback (E := E) p V) y := by
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hy
  have hi : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm y).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy, rfl⟩
  have hv := hV.mpullback_vectorField hc hi (by simp)
  exact (((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 1)).mdifferentiableAt
    (by simp)).comp y hv).differentiableAt

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chartPullback_pushforward {X : M → F}
    (hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) X)
    (p : M) (V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q) {y : E}
    (hy : y ∈ (chartAt E p).target) :
    fderiv ℝ (X ∘ (chartAt E p).symm) y (chartPullback (E := E) p V y) =
      immersionField X V ((chartAt E p).symm y) := by
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
  rw [manifold_chart_derivative hX p y hy]
  change mvfderiv 𝓘(ℝ, E) X ((chartAt E p).symm y)
    (J (J.toContinuousLinearMap.inverse (V ((chartAt E p).symm y)))) = _
  rw [ContinuousLinearMap.inverse_equiv]
  simp [immersionField]

set_option backward.isDefEq.respectTransparency false in
theorem chartPullback_lieBracket (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    {U V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q}
    (hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y))
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) ((chartAt E p).symm y)) :
    let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
    J (VectorField.lieBracket ℝ (chartPullback (E := E) p U) (chartPullback (E := E) p V) y) =
      VectorField.mlieBracket 𝓘(ℝ, E) U V ((chartAt E p).symm y) := by
  let J := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm.mfderiv hy
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hy
  let : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have hh := VectorField.mpullback_mlieBracket hU hV hc (by simp)
  have he := congrArg J hh
  change J (J.toContinuousLinearMap.inverse
    (VectorField.mlieBracket 𝓘(ℝ, E) U V ((chartAt E p).symm y))) = _ at he
  rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe, J.apply_symm_apply] at he
  simp only [← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ] at he ⊢
  convert! he.symm

end YAND
