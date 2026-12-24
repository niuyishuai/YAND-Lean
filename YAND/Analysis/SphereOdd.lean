import Mathlib.Tactic.NormNum
import YAND.Analysis.SphereMeasure

noncomputable section
open MeasureTheory Metric
namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Odd functions have zero Bochner integral against the actual spherical surface measure. -/
theorem sphere_integral_odd (G : E → F) (hG : ∀ x : E, G (-x) = -G x) :
    (∫ θ : sphere (0 : E) 1, G θ ∂(volume : Measure E).toSphere) = 0 := by
  let A : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have h := (orthogonalSphereMap_measurePreserving A).integral_comp
    (orthogonalSphereMap A).measurableEmbedding (fun θ : sphere (0 : E) 1 => G θ)
  simp only [orthogonalSphereMap_coe, A, LinearIsometryEquiv.coe_neg, hG, integral_neg] at h
  have hz : (∫ θ : sphere (0 : E) 1, G θ ∂(volume : Measure E).toSphere) +
      (∫ θ : sphere (0 : E) 1, G θ ∂(volume : Measure E).toSphere) = 0 := by
    nth_rw 1 [← h]
    exact neg_add_cancel _
  have hz₂ : (2 : ℝ) • (∫ θ : sphere (0 : E) 1, G θ ∂(volume : Measure E).toSphere) = 0 := by
    simpa only [two_smul] using hz
  exact (smul_eq_zero.mp hz₂).resolve_left (by norm_num)

end YAND
