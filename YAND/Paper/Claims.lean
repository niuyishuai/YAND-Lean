import YAND.Core.Backtracking
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Real.Sqrt

/-!
Independent statements of Lemma 7.4 and the gradient bounds for Theorem 7.5.
Smoothness ties the objective to its actual Fréchet derivative and requires
a Lipschitz gradient; it does not assume a quadratic model or step existence.
-/

namespace YAND.Paper

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite first acceptance, and both step and decrease bounds for every first accepted step. -/
def ArmijoLemmaClaim : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d : E)
    (initial ratio c : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < L →
    IsDescentDirection g x d → 0 < initial → (1 / 2 : ℝ) ≤ ratio → ratio < 1 →
    0 < c → c < 1 →
    (∃ m, FirstArmijoIndex f g x d initial ratio c m) ∧
    ∀ m, FirstArmijoIndex f g x d initial ratio c m →
      min initial ((1 - c) / (L : ℝ) * (-inner (𝕜 := ℝ) (g x) d) / ‖d‖ ^ 2) ≤
        backtrackingStep initial ratio m ∧
      f (x + backtrackingStep initial ratio m • d) ≤
        f x - c * min (-initial * inner (𝕜 := ℝ) (g x) d)
          ((1 - c) / (L : ℝ) * (inner (𝕜 := ℝ) (g x) d) ^ 2 / ‖d‖ ^ 2)

/-- The pointwise, sublevel, and stationary branches used in Theorem 7.5, Step 2.
The value `fstar` is any global lower bound; attainment is not required. -/
def GradientBoundsClaim : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (fstar : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    (∀ y, fstar ≤ f y) →
    (∀ x, ‖g x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - fstar)) ∧
    (∀ x x0, f x ≤ f x0 →
      ‖g x‖ ≤ Real.sqrt (2 * (L : ℝ) * (f x0 - fstar))) ∧
    (∀ x, f x = fstar → g x = 0)

end YAND.Paper
