import YAND.Core.FunctionTransport
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace YAND

/-- The positive-gap branch uses the manuscript's exact ceil/log budget. -/
theorem geometric_le_tolerance {θ Δ ε : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (hgap : ε < Δ) {k : ℕ}
    (hk : Nat.ceil (θ⁻¹ * Real.log (Δ / ε)) ≤ k) :
    (1 - θ)^k * Δ ≤ ε := by
  have hΔ : 0 < Δ := hε.trans hgap
  have hbudget : Real.log (Δ / ε) ≤ θ * k := by
    have hh : θ⁻¹ * Real.log (Δ / ε) ≤ (k : ℝ) := Nat.ceil_le.mp hk
    have hm := mul_le_mul_of_nonneg_left hh hθ.le
    simpa [← mul_assoc, mul_inv_cancel₀ hθ.ne'] using hm
  have hpow : (1 - θ)^k ≤ Real.exp (-(θ * k)) := by
    calc
      _ ≤ (Real.exp (-θ))^k := pow_le_pow_left₀ (sub_nonneg.mpr hθ1.le)
        (Real.one_sub_le_exp_neg θ) k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he : Real.exp (-(θ * k)) ≤ ε / Δ := by
    calc
      _ ≤ Real.exp (-Real.log (Δ / ε)) := Real.exp_le_exp.mpr (neg_le_neg hbudget)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (div_pos hΔ hε)]; field_simp
  calc
    _ ≤ (ε / Δ) * Δ := mul_le_mul_of_nonneg_right (hpow.trans he) hΔ.le
    _ = ε := div_mul_cancel₀ _ hΔ.ne'

end YAND
