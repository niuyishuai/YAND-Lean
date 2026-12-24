import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace YAND.Paper
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Corollary 9.14, assuming precisely the corresponding sequences and base rate.
The stronger statement does not need exact-search optimality once these inputs hold. -/
def FunctionComplexityTransferClaim : Prop :=
  ∀ (B : E ≃L[ℝ] E) (φ f : E → ℝ) (x y : ℕ → E) (θ : ℝ),
    f = φ ∘ B → BddBelow (Set.range φ) → (∀ k, y k = B (x k)) →
    0 < θ → θ < 1 →
    let Δ := φ (y 0) - sInf (Set.range φ)
    (∀ k, φ (y k) - sInf (Set.range φ) ≤ (1-θ)^k * Δ) →
    0 ≤ Δ ∧ sInf (Set.range f) = sInf (Set.range φ) ∧
    (∀ k, f (x k) - sInf (Set.range f) = φ (y k) - sInf (Set.range φ)) ∧
    (∀ k, f (x k) - sInf (Set.range f) ≤ (1-θ)^k * Δ) ∧
    (∀ ε : ℝ, 0 < ε →
      (Δ ≤ ε → f (x 0) - sInf (Set.range f) ≤ ε) ∧
      (ε < Δ → ∀ k : ℕ, Nat.ceil (θ⁻¹ * Real.log (Δ/ε)) ≤ k →
        f (x k) - sInf (Set.range f) ≤ ε))

end YAND.Paper
