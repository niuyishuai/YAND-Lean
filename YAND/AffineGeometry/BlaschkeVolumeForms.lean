import YAND.AffineGeometry.VolumeForms
import YAND.AffineGeometry.ParametricPatch

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The existing Blaschke normalization is equality of genuine alternating forms. -/
theorem IsParametricBlaschkeFieldOn.volumeForms
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) {x : ι → ℝ} (hx : x ∈ U) :
    ∃ s : AffineTransversal (fderiv ℝ X x), s.vector = η x ∧
      parametricInducedVolumeForm (fderiv ℝ X x) (η x) =
        parametricMetricVolumeForm (parametricFundamentalMatrix s) := by
  obtain ⟨_, s, hs, _, hv, _⟩ := hη x hx
  refine ⟨s, hs, (parametricVolumeForms_eq_iff _ _ _).2 ?_⟩
  rwa [← hs]

end YAND
