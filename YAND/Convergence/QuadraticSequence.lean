import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology
namespace YAND
variable {E : Type*} [NormedAddCommGroup E]

/-- A local quadratic estimate preserves a sufficiently small ball and implies convergence. -/
theorem local_quadratic_sequence {x : ℕ → E} {z : E} {r C : ℝ}
    (hC : 0 ≤ C) (hCr : C * r ≤ 1 / 2)
    (h0 : ‖x 0 - z‖ < r)
    (hstep : ∀ k, ‖x k - z‖ < r → ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2) :
    (∀ k, ‖x k - z‖ < r) ∧
    (∀ k, ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2) ∧
    (∀ k, ‖x k - z‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0 - z‖) ∧
    Tendsto x atTop (𝓝 z) := by
  have hhalf : ∀ k, ‖x k - z‖ < r → ‖x (k + 1) - z‖ ≤ (1 / 2) * ‖x k - z‖ := by
    intro k hk
    have hh : C * ‖x k - z‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hk.le hC).trans hCr
    calc
      _ ≤ C * ‖x k - z‖ ^ 2 := hstep k hk
      _ = (C * ‖x k - z‖) * ‖x k - z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have hin : ∀ k, ‖x k - z‖ < r := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hh := hhalf k ih
      have hn := norm_nonneg (x k - z)
      change ‖x (k + 1) - z‖ < r
      linarith
  have hgeom : ∀ k, ‖x k - z‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0 - z‖ := by
    intro k
    exact le_geom (u := fun j => ‖x j - z‖) (c := (1 / 2 : ℝ))
      (by norm_num) k (fun j _ => hhalf j (hin j))
  refine ⟨hin, fun k => hstep k (hin k), hgeom, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) hgeom
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖x 0 - z‖

end YAND
