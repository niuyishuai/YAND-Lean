import YAND.Core.WolfeRun
import YAND.Descent.Angle
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Independent targets for Lemma 7.3 and Theorem 7.9.
The standard angle is used only for nonstationary direction assertions.
The global sums use its total extension, whose zero-gradient contribution is zero.
The gradient field is tied to the derivative of the same objective. -/

open Filter
open scoped Topology BigOperators
namespace YAND.Paper
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def AngleClaim : Prop :=
  ∀ (g t : E) (T : ℝ), g ≠ 0 → 0 ≤ T →
    inner (𝕜 := ℝ) t (‖g‖⁻¹ • g) = 0 → ‖t‖ ≤ T →
    let d := t - ‖g‖⁻¹ • g
    let θ := InnerProductGeometry.angle (-g) d
    let c := 1 / Real.sqrt (1 + T^2)
    0 ≤ θ ∧ θ ≤ Real.pi ∧
    Real.cos θ = -inner (𝕜 := ℝ) g d / (‖g‖ * ‖d‖) ∧
    0 < c ∧ c ≤ Real.cos θ ∧ c * ‖g‖ * ‖d‖ ≤ -inner (𝕜 := ℝ) g d

def StrongWolfeGlobalClaim : Prop :=
  ∀ (f : E → ℝ) (g : E → E) (L : NNReal) (x d t : ℕ → E) (c₁ c₂ T : ℝ),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    BddBelow (Set.range f) → 0 < c₁ → c₁ < c₂ → c₂ < 1 → 0 ≤ T →
    (∀ k, g (x k) = 0 → x (k+1) = x k) →
    (∀ k, g (x k) ≠ 0 → ∃ a, StrongWolfe f g (x k) (d k) a c₁ c₂ ∧
      x (k+1) = x k + a • d k) →
    (∀ k, g (x k) ≠ 0 → d k = t k - ‖g (x k)‖⁻¹ • g (x k)) →
    (∀ k, g (x k) ≠ 0 → inner (𝕜 := ℝ) (t k) (‖g (x k)‖⁻¹ • g (x k)) = 0) →
    (∀ k, g (x k) ≠ 0 → ‖t k‖ ≤ T) →
    let c := 1 / Real.sqrt (1 + T^2)
    let θ := fun k => InnerProductGeometry.angle (-g (x k)) (d k)
    let b := sInf (Set.range f)
    (∀ k, g (x k) ≠ 0 → c ≤ Real.cos (θ k)) ∧
    Summable (fun k => Real.cos (θ k)^2 * ‖g (x k)‖^2) ∧
    (∑' k, Real.cos (θ k)^2 * ‖g (x k)‖^2) ≤ (L : ℝ) * (f (x 0) - b) / (c₁ * (1-c₂)) ∧
    Summable (fun k => ‖g (x k)‖^2) ∧ Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0) ∧
    (∃ v : ℝ, Tendsto (f ∘ x) atTop (𝓝 v)) ∧
    (∀ K : ℕ, 0 < K → ∃ j < K, (∀ i < K, ‖g (x j)‖ ≤ ‖g (x i)‖) ∧
      ‖g (x j)‖ ≤ Real.sqrt ((L : ℝ) * (f (x 0) - b) / (c₁ * (1-c₂) * c^2)) / Real.sqrt K)

/-- Separate existence gate; no selected step or convergence hypothesis is supplied. -/
def StrongWolfeRunExistenceClaim : Prop :=
  ∀ (f : E → ℝ) (g direction : E → E) (L : NNReal) (c₁ c₂ : ℝ) (x0 : E),
    HasGradientFieldOn f g Set.univ → LipschitzWith L g → 0 < (L : ℝ) →
    BddBelow (Set.range f) → 0 < c₁ → c₁ < c₂ → c₂ < 1 →
    (∀ z, g z ≠ 0 → inner (𝕜 := ℝ) (g z) (direction z) < 0) →
    ∃ x : ℕ → E, x 0 = x0 ∧ (∀ k, g (x k) = 0 → x (k+1) = x k) ∧
      (∀ k, g (x k) ≠ 0 → ∃ a, StrongWolfe f g (x k) (direction (x k)) a c₁ c₂ ∧
        x (k+1) = x k + a • direction (x k))

end YAND.Paper
