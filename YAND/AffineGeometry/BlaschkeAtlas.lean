import YAND.AffineGeometry.ParametricGerm
import YAND.AffineGeometry.CoordinateHomeomorph
import YAND.AffineGeometry.ParametricGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem blaschkeField_openPartialHomeomorph_overlap
    {X Y η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)}
    (e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ))
    (he : e.MDifferentiable 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ))
    (hη : IsParametricBlaschkeFieldOn X e.target η)
    (hX : ContDiffOn ℝ 2 X e.target) (he2 : ContDiffOn ℝ 2 e e.source)
    (hpos : ∀ x ∈ e.source, 0 < (LinearMap.toMatrix' (fderiv ℝ e x).toLinearMap).det)
    (hXY : Set.EqOn (X ∘ e) Y e.source)
    (hζ : IsParametricBlaschkeFieldOn Y e.source ζ) : Set.EqOn ζ (η ∘ e) e.source := by
  have hp := (hη.pullback_openPartialHomeomorph e he hX he2 hpos).congr_parametrization e.open_source hXY
  exact hζ.unique hp e.open_source ((hX.comp he2 e.mapsTo).congr hXY.symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
  [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

/-- Genuine smooth manifold charts give identical geometric fields on oriented overlaps. -/
theorem blaschkeField_manifoldChart_agreement
    {X : M → ((ι ⊕ Unit) → ℝ)}
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) 2 X)
    (p q : OpenPartialHomeomorph M (ι → ℝ))
    (hp : p ∈ atlas (ι → ℝ) M) (hq : q ∈ atlas (ι → ℝ) M)
    {η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)}
    (hη : IsParametricBlaschkeFieldOn (X ∘ p.symm) p.target η)
    (hζ : IsParametricBlaschkeFieldOn (X ∘ q.symm) q.target ζ)
    (hpos : ∀ x ∈ (q.symm.trans p).source,
      0 < (LinearMap.toMatrix' (fderiv ℝ (q.symm.trans p) x).toLinearMap).det)
    {m : M} (hmp : m ∈ p.source) (hmq : m ∈ q.source) :
    ζ (q m) = η (p m) := by
  let e := q.symm.trans p
  have he : e.MDifferentiable 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, ι → ℝ)) hq).symm.trans
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, ι → ℝ)) hp)
  have he2 : ContDiffOn ℝ 2 e e.source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid
      (IsManifold.compatible_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ι → ℝ)) (n := 2) hq)
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ι → ℝ)) (n := 2) hp)))
  have hpX : ContDiffOn ℝ 2 (X ∘ p.symm) p.target :=
    contMDiffOn_iff_contDiffOn.mp (hX.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ι → ℝ)) (n := 2) hp)))
  have htarget : e.target ⊆ p.target := by
    intro z hz
    exact hz.1
  have hsource : e.source ⊆ q.target := by
    intro z hz
    exact hz.1
  have hXY : Set.EqOn ((X ∘ p.symm) ∘ e) (X ∘ q.symm) e.source := by
    intro z hz
    change X (p.symm (p (q.symm z))) = X (q.symm z)
    have hzP : q.symm z ∈ p.source := hz.2
    rw [p.left_inv hzP]
  have ha := blaschkeField_openPartialHomeomorph_overlap e he (hη.mono htarget)
    (hpX.mono htarget) he2 hpos hXY (hζ.mono hsource)
  have hm : q m ∈ e.source := by
    change q m ∈ q.target ∧ q.symm (q m) ∈ p.source
    exact ⟨q.map_source hmq, by rwa [q.left_inv hmq]⟩
  simpa [e, Function.comp_def, q.left_inv hmq] using ha hm

end YAND
