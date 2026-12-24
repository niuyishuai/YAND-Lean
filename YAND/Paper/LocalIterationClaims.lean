import YAND.AffineGeometry.ScaledDirection

open Filter Module
open scoped ContDiff Topology
namespace YAND.Paper
set_option maxSynthPendingDepth 10

/-- Theorem 7.16. Quadratic convergence of the scaled iteration with step lengths near one. -/
def LocalQuadraticIterationClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (z : E) (hdim : finrank ℝ E = Fintype.card ι + 1),
    ContDiffAt ℝ 3 f z → gradient f z = 0 →
    (∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) →
    ∀ K : ℝ, 0 ≤ K → ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (x : ℕ → E) (lam : ℕ → ℝ), ‖x 0 - z‖ < r →
        (∀ k, x (k + 1) = x k + lam k • scaledAffineDirection f hdim (x k)) →
        (∀ k, gradient f (x k) ≠ 0 → 0 < lam k) →
        (∀ k, gradient f (x k) ≠ 0 → |lam k - 1| ≤ K * ‖x k - z‖) →
        (∀ k, ‖x k - z‖ < r) ∧
        (∀ k, ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2) ∧
        Tendsto x atTop (𝓝 z)

end YAND.Paper
