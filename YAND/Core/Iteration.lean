import YAND.Core.Backtracking

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A normalized Armijo run, extended constantly after exact stationarity.
The fields record the algorithm and direction assumptions, not convergence. -/
structure NormalizedArmijoRun (f : E → ℝ) (g : E → E) (x d : ℕ → E)
    (initial : ℕ → ℝ) (ratio c lower T : ℝ) : Prop where
  stopped : ∀ k, g (x k) = 0 → x (k + 1) = x k
  step : ∀ k, g (x k) ≠ 0 → ∃ m,
    FirstArmijoIndex f g (x k) (d k) (initial k) ratio c m ∧
      x (k + 1) = x k + backtrackingStep (initial k) ratio m • d k
  normalized : ∀ k, g (x k) ≠ 0 → inner (𝕜 := ℝ) (g (x k)) (d k) = -‖g (x k)‖
  direction_bound : ∀ k, g (x k) ≠ 0 → ‖d k‖ ^ 2 ≤ 1 + T ^ 2
  initial_bound : ∀ k, lower ≤ initial k

/-- The exact uniform constant in the paper, equation (7.8). -/
noncomputable def armijoConstant (L c lower T G : ℝ) : ℝ :=
  c * min (lower / G) ((1 - c) / (L * (1 + T ^ 2)))

end YAND
