import YAND.Analysis.SpherePower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MeasureTheory Metric Module
open scoped InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def sphereFourthMoment (u v w z : E) : ℝ :=
  ∫ θ : sphere (0 : E) 1,
    ⟪u, (θ : E)⟫_ℝ * ⟪v, (θ : E)⟫_ℝ * ⟪w, (θ : E)⟫_ℝ * ⟪z, (θ : E)⟫_ℝ
      ∂(volume : Measure E).toSphere

theorem sphereFourth_integrable (u v w z : E) :
    Integrable (fun θ : sphere (0 : E) 1 =>
      ⟪u, (θ : E)⟫_ℝ * ⟪v, (θ : E)⟫_ℝ * ⟪w, (θ : E)⟫_ℝ * ⟪z, (θ : E)⟫_ℝ)
      (volume : Measure E).toSphere := sphere_continuous_integrable _ (by fun_prop)

set_option maxHeartbeats 1200000 in
/-- Polarization determines the true fourth-moment tensor from one diagonal moment. -/
theorem sphereFourthMoment_pairing_of_unit {e : E} (he : ‖e‖ = 1) (u v w z : E) :
    sphereFourthMoment u v w z = spherePowerMoment e 4 / 3 *
      (⟪u, v⟫_ℝ * ⟪w, z⟫_ℝ + ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ + ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ) := by
  have hp (θ : sphere (0 : E) 1) :
      192 * (⟪u, (θ : E)⟫_ℝ * ⟪v, (θ : E)⟫_ℝ * ⟪w, (θ : E)⟫_ℝ * ⟪z, (θ : E)⟫_ℝ) =
        ⟪u + v + w + z, (θ : E)⟫_ℝ ^ 4 - ⟪u + v + w - z, (θ : E)⟫_ℝ ^ 4 -
        ⟪u + v - w + z, (θ : E)⟫_ℝ ^ 4 + ⟪u + v - w - z, (θ : E)⟫_ℝ ^ 4 -
        ⟪u - v + w + z, (θ : E)⟫_ℝ ^ 4 + ⟪u - v + w - z, (θ : E)⟫_ℝ ^ 4 +
        ⟪u - v - w + z, (θ : E)⟫_ℝ ^ 4 - ⟪u - v - w - z, (θ : E)⟫_ℝ ^ 4 := by
    simp only [inner_add_left, inner_sub_left]
    ring
  have hI : 192 * sphereFourthMoment u v w z =
      spherePowerMoment (u + v + w + z) 4 - spherePowerMoment (u + v + w - z) 4 -
      spherePowerMoment (u + v - w + z) 4 + spherePowerMoment (u + v - w - z) 4 -
      spherePowerMoment (u - v + w + z) 4 + spherePowerMoment (u - v + w - z) 4 +
      spherePowerMoment (u - v - w + z) 4 - spherePowerMoment (u - v - w - z) 4 := by
    have hi := integral_congr_ae (μ := (volume : Measure E).toSphere) (Filter.Eventually.of_forall hp)
    simpa (disch := exact sphere_continuous_integrable _ (by fun_prop)) only
      [integral_add, integral_sub, integral_const_mul, sphereFourthMoment, spherePowerMoment] using hi
  have hnorm (a : E) : spherePowerMoment a 4 = spherePowerMoment e 4 * ⟪a, a⟫_ℝ ^ 2 := by
    rw [spherePowerMoment_eq_norm_pow he a 4, real_inner_self_eq_norm_sq]
    ring
  rw [hnorm (u + v + w + z), hnorm (u + v + w - z),
    hnorm (u + v - w + z), hnorm (u + v - w - z),
    hnorm (u - v + w + z), hnorm (u - v + w - z),
    hnorm (u - v - w + z), hnorm (u - v - w - z)] at hI
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm] at hI
  linear_combination hI / 192

end YAND
