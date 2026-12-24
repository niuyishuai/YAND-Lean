import YAND.Core.Iteration
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Independent targets for Theorem 7.5.
The normalized-direction fields are exactly equation (7.1). The finite branch
uses exact stationarity and a constant extension. No convergence is assumed. -/

open Filter
open scoped Topology

namespace YAND.Paper

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ArmijoGlobalClaim [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d : ℕ → E)
    (initial : ℕ → ℝ) (ratio c lower T : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    BddBelow (Set.range f) → 0 < lower → (1 / 2 : ℝ) ≤ ratio → ratio < 1 →
    0 < c → c < 1 → NormalizedArmijoRun f g x d initial ratio c lower T →
    (∃ k, g (x k) = 0 ∧ ∀ j, x (k + j) = x k) ∨
    ((∀ k, g (x k) ≠ 0) ∧ StrictAnti (f ∘ x) ∧
      (∃ v : ℝ, Tendsto (f ∘ x) atTop (𝓝 v)) ∧
      Summable (fun k => ‖g (x k)‖ ^ 2) ∧
      Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0) ∧
      (∀ (z : E) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 z) → g z = 0) ∧
      (Bornology.IsBounded (Set.range x) →
        ∃ (z : E) (φ : ℕ → ℕ), g z = 0 ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z)))

/-- Separate existence gate: smoothness and direction policies must produce a run. -/
def ArmijoRunExistenceClaim : Prop :=
  ∀ (f : E → ℝ) (g direction : E → E) (trial : E → ℝ) (L : NNReal)
    (ratio c lower T : ℝ) (x0 : E),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    0 < lower → 0 < ratio → ratio < 1 → 0 < c → c < 1 →
    (∀ z, g z ≠ 0 → inner (𝕜 := ℝ) (g z) (direction z) = -‖g z‖) →
    (∀ z, g z ≠ 0 → ‖direction z‖ ^ 2 ≤ 1 + T ^ 2) →
    (∀ z, lower ≤ trial z) →
    ∃ x : ℕ → E, x 0 = x0 ∧
      NormalizedArmijoRun f g x (direction ∘ x) (trial ∘ x) ratio c lower T

/-- The PL rate assertions, including initial and later stationary termination.
The lower value is the infimum of the same objective, not an assumed minimizer. -/
def ArmijoPLRateClaim : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d : ℕ → E)
    (initial : ℕ → ℝ) (ratio c lower T μ : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    BddBelow (Set.range f) → 0 < lower → (1 / 2 : ℝ) ≤ ratio → ratio < 1 →
    0 < c → c < 1 → 0 < μ → μ ≤ (L : ℝ) →
    (∀ z, 2 * μ * (f z - sInf (Set.range f)) ≤ ‖g z‖ ^ 2) →
    NormalizedArmijoRun f g x d initial ratio c lower T →
    let b := sInf (Set.range f)
    (f (x 0) = b → ∀ k, x k = x 0 ∧ f (x k) = b) ∧
    (∀ k, g (x k) = 0 → f (x k) = b) ∧
    (b < f (x 0) →
      let κ := armijoConstant L c lower T (Real.sqrt (2 * (L : ℝ) * (f (x 0) - b)))
      (0 < 2 * μ * κ ∧ 2 * μ * κ ≤ 1 / 2) ∧
      (∀ k, f (x (k + 1)) - b ≤ (1 - 2 * μ * κ) * (f (x k) - b)) ∧
      (∀ k, f (x k) - b ≤ (1 - 2 * μ * κ) ^ k * (f (x 0) - b)))

end YAND.Paper
