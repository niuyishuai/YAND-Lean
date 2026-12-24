import YAND.Analysis.SphereMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Metric Module
open scoped InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual power moments of a linear functional against standard spherical measure. -/
noncomputable def spherePowerMoment (v : E) (k : ℕ) : ℝ :=
  ∫ θ : sphere (0 : E) 1, ⟪v, (θ : E)⟫_ℝ ^ k ∂(volume : Measure E).toSphere

theorem sphere_continuous_integrable (F : sphere (0 : E) 1 → ℝ) (hF : Continuous F) :
    Integrable F (volume : Measure E).toSphere :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

theorem spherePower_integrable (v : E) (k : ℕ) :
    Integrable (fun θ : sphere (0 : E) 1 => ⟪v, (θ : E)⟫_ℝ ^ k) (volume : Measure E).toSphere :=
  sphere_continuous_integrable _ (by fun_prop)

theorem spherePowerMoment_orthogonal (A : E ≃ₗᵢ[ℝ] E) (v : E) (k : ℕ) :
    spherePowerMoment (A v) k = spherePowerMoment v k := by
  have hh := sphere_integral_orthogonal A (fun θ : sphere (0 : E) 1 => ⟪A v, (θ : E)⟫_ℝ ^ k)
  simpa only [orthogonalSphereMap_coe, LinearIsometryEquiv.inner_map_map, spherePowerMoment] using hh.symm

theorem spherePowerMoment_smul (a : ℝ) (v : E) (k : ℕ) :
    spherePowerMoment (a • v) k = a ^ k * spherePowerMoment v k := by
  simp only [spherePowerMoment, real_inner_smul_left, mul_pow, integral_const_mul]

theorem spherePowerMoment_eq_of_norm_eq {v w : E} (h : ‖v‖ = ‖w‖) (k : ℕ) :
    spherePowerMoment v k = spherePowerMoment w k := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hh := spherePowerMoment_orthogonal (Submodule.reflection (ℝ ∙ (v - w))ᗮ) v k
  rw [Submodule.reflection_sub h] at hh
  exact hh.symm

theorem spherePowerMoment_eq_norm_pow {e : E} (he : ‖e‖ = 1) (v : E) (k : ℕ) :
    spherePowerMoment v k = ‖v‖ ^ k * spherePowerMoment e k := by
  have hn : ‖v‖ = ‖‖v‖ • e‖ := by simp [norm_smul, he]
  rw [spherePowerMoment_eq_of_norm_eq hn k, spherePowerMoment_smul]

end YAND
