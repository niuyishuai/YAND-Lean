import YAND.Core.ExactSearch
import YAND.Paper.GlobalClaims

/-! Independent statements for Lemma 7.11 and Theorems 7.12/7.13. -/

namespace YAND.Paper

def ExactDecreaseClaim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d : E) (T a : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) → g x ≠ 0 →
    inner (𝕜 := ℝ) (g x) d = -‖g x‖ → ‖d‖ ^ 2 ≤ 1 + T ^ 2 →
    0 ≤ a → (∀ b : ℝ, 0 ≤ b → f (x + a • d) ≤ f (x + b • d)) →
    0 < a ∧ f (x + a • d) ≤ f x - ‖g x‖ ^ 2 / (2 * (L : ℝ) * (1 + T ^ 2))

def ExactPLRateClaim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d : ℕ → E) (T μ : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    BddBelow (Set.range f) → 0 < μ → μ ≤ (L : ℝ) →
    (∀ z, 2 * μ * (f z - sInf (Set.range f)) ≤ ‖g z‖ ^ 2) →
    NormalizedExactRun f g x d T →
    let b := sInf (Set.range f)
    let ρ := μ / ((L : ℝ) * (1 + T ^ 2))
    (0 < ρ ∧ ρ ≤ 1) ∧
    (∀ k, f (x (k + 1)) - b ≤ (1 - ρ) * (f (x k) - b)) ∧
    (∀ k, f (x k) - b ≤ (1 - ρ) ^ k * (f (x 0) - b)) ∧
    (f (x 0) = b → ∀ k, x k = x 0) ∧
    (∀ k, g (x k) = 0 → f (x k) = b ∧ ∀ j, x (k + j) = x k) ∧
    (ρ = 1 → f (x 1) = b ∧ ∀ j, x (1 + j) = x 1)

/-- Theorem 7.13 combines both universal run guarantees with the comparison of
their displayed coefficients. It asserts no comparison of observed speeds. -/
def ExactComparisonClaim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ArmijoPLRateClaim E ∧ ExactPLRateClaim E ∧
  ∀ (L μ lower T G : ℝ), 0 < L → 0 < μ → 0 < lower → 0 < G →
    (∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      2 * μ * armijoConstant L c lower T G ≤ 2 * μ * armijoConstant L (1 / 2) lower T G) ∧
    (let rA := 2 * μ * armijoConstant L (1 / 2) lower T G
     let rE := μ / (L * (1 + T ^ 2))
     2 * rA ≤ rE ∧
     (rE = 2 * rA ↔ 1 / (2 * L * (1 + T ^ 2)) ≤ lower / G) ∧
     (lower / G < 1 / (2 * L * (1 + T ^ 2)) →
       rE / rA = G / (lower * L * (1 + T ^ 2)) ∧ 2 < rE / rA))

end YAND.Paper
