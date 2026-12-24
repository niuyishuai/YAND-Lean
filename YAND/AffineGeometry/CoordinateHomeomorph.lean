import YAND.AffineGeometry.ReparametrizationField
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine differentiable local coordinate map supplies its own invertible derivative. -/
theorem IsParametricBlaschkeFieldOn.pullback_openPartialHomeomorph
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)}
    (e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ))
    (he : e.MDifferentiable 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ))
    (hη : IsParametricBlaschkeFieldOn X e.target η)
    (hX : ContDiffOn ℝ 2 X e.target) (he2 : ContDiffOn ℝ 2 e e.source)
    (hpos : ∀ x ∈ e.source, 0 < (LinearMap.toMatrix' (fderiv ℝ e x).toLinearMap).det) :
    IsParametricBlaschkeFieldOn (X ∘ e) e.source (η ∘ e) := by
  let J : ∀ x ∈ e.source, (ι → ℝ) ≃L[ℝ] (ι → ℝ) := fun x hx => he.mfderiv hx
  have hJ : ∀ x hx, fderiv ℝ e x = (J x hx).toContinuousLinearMap := by
    intro x hx
    change fderiv ℝ e x = mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) e x
    rw [mfderiv_eq_fderiv]
  exact hη.reparametrize e.open_target e.open_source hX he2 e.mapsTo J hJ
    (fun x hx => by
      change 0 < (LinearMap.toMatrix' (J x hx).toContinuousLinearMap.toLinearMap).det
      rw [← hJ x hx]
      exact hpos x hx)

end YAND
