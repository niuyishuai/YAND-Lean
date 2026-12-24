import YAND.Analysis.QuadraticTaylorKernel
import Mathlib.Tactic.Linarith
open Set
open scoped ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual local sublevel ray is the full interval below the constructed annular boundary. -/
theorem local_radial_sublevel_iff {f : E → ℝ} {δ s ρ : ℝ}
    (hs : 0 < s) (hsδ : 2 * s < δ)
    (hf : ∀ u : E, ‖u‖ < δ → ContDiffAt ℝ 2 f u)
    (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0)
    (hb : ∀ u : E, ‖u‖ < δ →
      (1 / 3 : ℝ) * ‖u‖ ^ 2 ≤ f u ∧ f u ≤ (2 / 3 : ℝ) * ‖u‖ ^ 2)
    (θ : E) (hθ : ‖θ‖ = 1) (hρ : 1 < ρ ∧ ρ < 2)
    (ha : ∀ r ∈ Icc (1 : ℝ) 2,
      quadraticTaylorKernel f s (r • θ) ≤ 1 ↔ r ≤ ρ)
    {r : ℝ} (hr : 0 ≤ r) :
    (‖s • (r • θ)‖ < δ ∧ f (s • (r • θ)) ≤ s ^ 2) ↔ r ≤ ρ := by
  have hn : ‖s • (r • θ)‖ = s * r := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg hr, hθ, mul_one]
  have hsq : 0 < s ^ 2 := sq_pos_of_pos hs
  have hsmall (hr2 : r ≤ 2) : ‖s • (r • θ)‖ < δ := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left hr2 hs.le
    linarith
  have heq (hx : ‖s • (r • θ)‖ < δ) :
      f (s • (r • θ)) = s ^ 2 * quadraticTaylorKernel f s (r • θ) := by
    apply quadraticTaylorKernel_factorization s (r • θ) _ h0 hD
    intro t ht
    apply hf
    calc
      ‖t • (s • (r • θ))‖ = t * ‖s • (r • θ)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ 1 * ‖s • (r • θ)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δ := by simpa only [one_mul] using hx
  constructor
  · rintro ⟨hx, hfx⟩
    have hlo := (hb _ hx).1
    rw [hn] at hlo
    have hr2 : r < 2 := by
      by_contra hnot
      have hr2' : 2 ≤ r := le_of_not_gt hnot
      have hh : (4 : ℝ) ≤ r ^ 2 := by nlinarith
      have hh' := mul_le_mul_of_nonneg_left hh hsq.le
      nlinarith
    by_cases hr1 : r < 1
    · exact hr1.le.trans hρ.1.le
    · apply (ha r ⟨le_of_not_gt hr1, hr2.le⟩).mp
      apply (mul_le_mul_iff_right₀ hsq).mp
      rw [← heq hx, mul_one]
      exact hfx
  · intro hrr
    have hx := hsmall (hrr.trans hρ.2.le)
    refine ⟨hx, ?_⟩
    by_cases hr1 : r ≤ 1
    · have hhi := (hb _ hx).2
      rw [hn] at hhi
      have hh : r ^ 2 ≤ (1 : ℝ) := by nlinarith
      have hh' := mul_le_mul_of_nonneg_left hh hsq.le
      nlinarith
    · have hq := (ha r ⟨(lt_of_not_ge hr1).le, hrr.trans hρ.2.le⟩).mpr hrr
      rw [heq hx]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hsq.le

end YAND
