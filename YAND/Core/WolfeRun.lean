import YAND.Core.LineSearch

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A genuine weak-Wolfe trajectory, extended constantly after exact stationarity. -/
structure WolfeRun (f : E → ℝ) (g : E → E) (x d : ℕ → E) (c₁ c₂ : ℝ) : Prop where
  stopped : ∀ k, g (x k) = 0 → x (k + 1) = x k
  step : ∀ k, g (x k) ≠ 0 → ∃ a, Wolfe f g (x k) (d k) a c₁ c₂ ∧
    x (k + 1) = x k + a • d k
  descent : ∀ k, g (x k) ≠ 0 → IsDescentDirection g (x k) (d k)

end YAND
