import YAND.Core.Rescaling

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- An attained minimum on the nonnegative search ray used in Section 6. -/
def ExactRayStep (f : E → ℝ) (x d : E) (a : ℝ) : Prop :=
  0 ≤ a ∧ IsMinOn (fun t : ℝ => f (x + t • d)) (Set.Ici 0) a

/-- An actual exact-search sequence, extended constantly after exact stationarity. -/
structure NormalizedExactRun (f : E → ℝ) (g : E → E) (x d : ℕ → E) (T : ℝ) : Prop where
  stopped : ∀ k, g (x k) = 0 → x (k + 1) = x k
  step : ∀ k, g (x k) ≠ 0 → ∃ a, ExactRayStep f (x k) (d k) a ∧ x (k + 1) = x k + a • d k
  normalized : ∀ k, g (x k) ≠ 0 → inner (𝕜 := ℝ) (g (x k)) (d k) = -‖g (x k)‖
  direction_bound : ∀ k, g (x k) ≠ 0 → ‖d k‖ ^ 2 ≤ 1 + T ^ 2

end YAND
