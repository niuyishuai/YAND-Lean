import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual integral remainder gives a nonsingular quadratic rescaling at the origin. -/
noncomputable def quadraticTaylorKernel (f : E → ℝ) (s : ℝ) (y : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (s • y)) y y

theorem quadraticTaylorKernel_zero (f : E → ℝ) (y : E) :
    quadraticTaylorKernel f 0 y = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) 0 y y := by
  simp only [quadraticTaylorKernel, zero_smul, smul_zero,
    intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- No global differentiability is needed: only the actual radial segment is used. -/
theorem quadraticTaylorKernel_factorization {f : E → ℝ} (s : ℝ) (y : E)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (t • (s • y)))
    (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0) :
    f (s • y) = s ^ 2 * quadraticTaylorKernel f s y := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := 0) (y := s • y)
    (n := 1) (by
      intro t ht
      simpa only [zero_add] using
        (hf t ht).of_le (show ((1 : ℕ) : ℕ∞ω) + 1 ≤ 2 by norm_num))
  have heq : f (s • y) = ∫ t in (0 : ℝ)..1,
      (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (s • y)) (s • y) (s • y) := by
    simpa [Finset.sum_range_succ, iteratedFDeriv_two_apply, h0, hD] using ht
  rw [heq, quadraticTaylorKernel, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

theorem quadraticTaylorKernel_eq_quotient {f : E → ℝ} {s : ℝ} (hs : s ≠ 0) (y : E)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (t • (s • y)))
    (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0) :
    quadraticTaylorKernel f s y = f (s • y) / s ^ 2 := by
  rw [quadraticTaylorKernel_factorization s y hf h0 hD]
  field_simp [hs]

end YAND
