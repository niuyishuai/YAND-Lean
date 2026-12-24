import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-!
General line-search interfaces, independent of a particular descent algorithm.
The supplied vector field `g` represents the gradient only when accompanied by
`HasGradientFieldOn`; predicates alone do not assert differentiability.
-/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tie the supplied vector field to the actual Fréchet derivative on a domain. -/
def HasGradientFieldOn (f : E → ℝ) (g : E → E) (s : Set E) : Prop :=
  ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x

/-- Strict descent excludes stationary points and zero directions. -/
def IsDescentDirection (g : E → E) (x p : E) : Prop :=
  inner (𝕜 := ℝ) (g x) p < 0

/-- Armijo sufficient decrease, including the admissible step/parameter range. -/
def Armijo (f : E → ℝ) (g : E → E) (x p : E) (α c₁ : ℝ) : Prop :=
  0 < α ∧ 0 < c₁ ∧ c₁ < 1 ∧
    f (x + α • p) ≤ f x + c₁ * α * inner (𝕜 := ℝ) (g x) p

/-- Weak Wolfe curvature together with Armijo and `0 < c₁ < c₂ < 1`. -/
def Wolfe (f : E → ℝ) (g : E → E) (x p : E) (α c₁ c₂ : ℝ) : Prop :=
  Armijo f g x p α c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
    c₂ * inner (𝕜 := ℝ) (g x) p ≤ inner (𝕜 := ℝ) (g (x + α • p)) p

/-- Strong Wolfe bounds the absolute directional derivative at the new point. -/
def StrongWolfe (f : E → ℝ) (g : E → E) (x p : E) (α c₁ c₂ : ℝ) : Prop :=
  Armijo f g x p α c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
    |inner (𝕜 := ℝ) (g (x + α • p)) p| ≤ c₂ * |inner (𝕜 := ℝ) (g x) p|

/-- A positive Armijo step along a strict descent direction strictly lowers `f`. -/
theorem Armijo.strict_decrease {f : E → ℝ} {g : E → E} {x p : E} {α c₁ : ℝ}
    (h : Armijo f g x p α c₁) (hd : IsDescentDirection g x p) :
    f (x + α • p) < f x := by
  rcases h with ⟨hα, hc₁, _, hdecrease⟩
  have hneg : c₁ * α * inner (𝕜 := ℝ) (g x) p < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc₁ hα) hd
  linarith

/-- On a descent direction strong Wolfe implies weak Wolfe. No step exists by fiat. -/
theorem StrongWolfe.toWolfe {f : E → ℝ} {g : E → E} {x p : E} {α c₁ c₂ : ℝ}
    (h : StrongWolfe f g x p α c₁ c₂) (hd : IsDescentDirection g x p) :
    Wolfe f g x p α c₁ c₂ := by
  rcases h with ⟨ha, h₁₂, h₂, hcurv⟩
  refine ⟨ha, h₁₂, h₂, ?_⟩
  have hnonpos : inner (𝕜 := ℝ) (g x) p ≤ 0 := le_of_lt hd
  rw [abs_of_nonpos hnonpos] at hcurv
  have hlow := neg_abs_le (inner (𝕜 := ℝ) (g (x + α • p)) p)
  linarith

end YAND
