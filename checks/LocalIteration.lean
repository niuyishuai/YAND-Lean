import YAND
import YAND.AffineGeometry.ScaledDirection

open Filter Module
open scoped ContDiff Topology
namespace LocalIterationValidation
set_option maxSynthPendingDepth 10
open YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem theorem716 : Paper.LocalQuadraticIterationClaim ι E :=
  Paper.local_quadratic_iteration ι E



theorem strictlyQuadraticScalarSequence (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1 / 2)
    (x : ℕ → ℝ) (hx : x 0 = a) (hs : ∀ k, x (k + 1) = (x k) ^ 2) :
    (∀ k, |x k| < 1 / 2) ∧ Tendsto x atTop (𝓝 0) := by
  have h0 : ‖x 0 - (0 : ℝ)‖ < 1 / 2 := by simpa [hx, Real.norm_of_nonneg ha] using ha1
  have hstep : ∀ k, ‖x k - (0 : ℝ)‖ < 1 / 2 →
      ‖x (k + 1) - (0 : ℝ)‖ ≤ (1 : ℝ) * ‖x k - (0 : ℝ)‖ ^ 2 := by
    intro k _
    simp [hs, norm_pow]
  obtain ⟨hin, _, _, ht⟩ := local_quadratic_sequence (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) * (1 / 2) ≤ 1 / 2) h0 hstep
  exact ⟨by simpa [Real.norm_eq_abs] using hin, ht⟩

#print axioms theorem716
#print axioms strictlyQuadraticScalarSequence
end LocalIterationValidation
