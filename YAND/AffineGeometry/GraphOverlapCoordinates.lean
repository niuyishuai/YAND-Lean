import YAND.AffineGeometry.GraphEmbedding
open Filter
open scoped Topology ContDiff
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tangential block of an ambient coordinate map preserving the horizontal tangent plane. -/
noncomputable def graphUpperBlock (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).comp (A.toContinuousLinearMap.comp (graphTangent 0))

omit [DecidableEq ι] in
theorem graphUpperBlock_injective (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ))
    (hA : ∀ u : ι → ℝ, (A (u, 0)).2 = 0) : Function.Injective (graphUpperBlock A) := by
  intro u v huv
  change (A (u, 0)).1 = (A (v, 0)).1 at huv
  have he : A (u, 0) = A (v, 0) := Prod.ext huv (by rw [hA, hA])
  exact congrArg Prod.fst (A.injective he)

noncomputable def graphUpperEquiv (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ))
    (hA : ∀ u : ι → ℝ, (A (u, 0)).2 = 0) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  ContinuousLinearEquiv.ofBijective (graphUpperBlock A)
    (LinearMap.ker_eq_bot.mpr (graphUpperBlock_injective A hA))
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective).mp (graphUpperBlock_injective A hA)))

noncomputable def graphChangeParameter
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (ψ : (ι → ℝ) → ℝ) (u : ι → ℝ) : ι → ℝ :=
  (A (u, ψ u)).1

omit [Fintype ι] [DecidableEq ι] in
theorem graphChangeParameter_zero
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) {ψ : (ι → ℝ) → ℝ} (hz : ψ 0 = 0) :
    graphChangeParameter A ψ 0 = 0 := by
  simp only [graphChangeParameter, hz]
  exact congrArg Prod.fst A.map_zero

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem graphChangeParameter_contDiffAt
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) {ψ : (ι → ℝ) → ℝ} {n : WithTop ℕ∞}
    (hψ : ContDiffAt ℝ n ψ 0) : ContDiffAt ℝ n (graphChangeParameter A ψ) 0 :=
  (A.contDiff.contDiffAt.comp 0 (contDiffAt_id.prodMk hψ)).fst

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem graphChangeParameter_fderiv
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) {ψ : (ι → ℝ) → ℝ}
    (hψ : DifferentiableAt ℝ ψ 0) (hD : fderiv ℝ ψ 0 = 0) :
    fderiv ℝ (graphChangeParameter A ψ) 0 = graphUpperBlock A := by
  have hh := ((ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).hasFDerivAt.comp 0
    (A.hasFDerivAt.comp 0 (hasFDerivAt_graph hψ.hasFDerivAt))).fderiv
  rw [hD] at hh
  exact hh

omit [DecidableEq ι] in
theorem coordinateGraph_overlap_germ
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) {ψ χ : (ι → ℝ) → ℝ}
    (he : ∀ᶠ u in 𝓝 (0 : ι → ℝ), χ (graphChangeParameter A ψ u) = (A (u, ψ u)).2) :
    coordinateGraph χ ∘ graphChangeParameter A ψ =ᶠ[𝓝 (0 : ι → ℝ)]
      fun u => graphCoordinateEmbedding (A (u, ψ u)) := by
  filter_upwards [he] with u hu
  change graphCoordinateEmbedding (graphChangeParameter A ψ u, χ (graphChangeParameter A ψ u)) = _
  congr 1
  exact Prod.ext rfl hu

end YAND
