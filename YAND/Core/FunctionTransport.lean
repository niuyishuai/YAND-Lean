import Mathlib.Data.Set.Image
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace YAND

/-- A bijection transports the actual infimum, with no attainment assumption. -/
theorem infimum_comp_equiv {E F : Type*} (B : E ≃ F) (φ : F → ℝ) :
    sInf (Set.range (φ ∘ B)) = sInf (Set.range φ) := by
  rw [B.surjective.range_comp]

theorem corresponding_function_gaps {E F : Type*} (B : E ≃ F) (φ : F → ℝ)
    {f : E → ℝ} (hf : f = φ ∘ B) {x : ℕ → E} {y : ℕ → F}
    (hxy : ∀ k, y k = B (x k)) (k : ℕ) :
    f (x k) - sInf (Set.range f) = φ (y k) - sInf (Set.range φ) := by
  rw [hf, infimum_comp_equiv, hxy k]
  rfl

end YAND
