import YAND.Paper.GlobalClaims
import Mathlib.Analysis.Convex.Strong

/-! Independent statement of Theorem 7.6.
The minimizer and all rate bounds are conclusions. PL and quadratic growth
are not additional hypotheses. The iteration uses exact stationarity. -/

namespace YAND.Paper
open Filter
open scoped Topology

def ArmijoStrongConvexClaim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d : ℕ → E)
    (initial : ℕ → ℝ) (ratio c lower T μ : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    0 < lower → (1 / 2 : ℝ) ≤ ratio → ratio < 1 → 0 < c → c < 1 →
    0 < μ → μ ≤ (L : ℝ) → StrongConvexOn Set.univ μ f →
    NormalizedArmijoRun f g x d initial ratio c lower T →
    ∃ z : E, (∀ y, f z ≤ f y) ∧ (∀ w, (∀ y, f w ≤ f y) → w = z) ∧ g z = 0 ∧
      (x 0 = z → ∀ k, x k = z) ∧
      (∀ k, g (x k) = 0 → x k = z ∧ ∀ j, x (k + j) = z) ∧
      (x 0 ≠ z →
        let κ := armijoConstant L c lower T (Real.sqrt (2 * (L : ℝ) * (f (x 0) - f z)))
        let ρ := 2 * μ * κ
        (0 < ρ ∧ ρ ≤ 1 / 2) ∧
        (∀ k, f (x (k + 1)) - f z ≤ (1 - ρ) * (f (x k) - f z)) ∧
        (∀ k, f (x k) - f z ≤ (1 - ρ) ^ k * (f (x 0) - f z)) ∧
        (∀ k, ‖x k - z‖ ^ 2 ≤ (2 / μ) * (f (x 0) - f z) * (1 - ρ) ^ k) ∧
        (∀ k, ‖g (x k)‖ ^ 2 ≤ 2 * (L : ℝ) * (f (x 0) - f z) * (1 - ρ) ^ k) ∧
        (0 < Real.sqrt (1 - ρ) ∧ Real.sqrt (1 - ρ) < 1) ∧
        (∀ k, ‖x k - z‖ ≤ Real.sqrt ((2 / μ) * (f (x 0) - f z)) *
          (Real.sqrt (1 - ρ)) ^ k) ∧
        (∀ k, ‖g (x k)‖ ≤ Real.sqrt (2 * (L : ℝ) * (f (x 0) - f z)) *
          (Real.sqrt (1 - ρ)) ^ k) ∧
        Tendsto x atTop (𝓝 z) ∧ Tendsto (g ∘ x) atTop (𝓝 0))

end YAND.Paper
