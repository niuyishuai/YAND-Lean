import YAND.Core.LineSearch
import Mathlib.Order.Filter.Extr

/-!
Positive rescaling of a direction preserves the search ray. Dividing the
step length by the same factor preserves both exact minimization (Lemma 9.5)
and the Armijo acceptance test (Theorem 9.8).
-/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rescaled_step (x d : E) (a : ℝ) {scale : ℝ} (hs : scale ≠ 0) :
    x + (a / scale) • (scale • d) = x + a • d := by
  rw [smul_smul, div_mul_cancel₀ _ hs]

/-- A positive step that minimizes the objective on the open ray in Lemma 9.5.
The set of such steps can be empty or contain more than one element. -/
def ExactLineSearchStep (f : E → ℝ) (x d : E) (a : ℝ) : Prop :=
  0 < a ∧ IsMinOn (fun b : ℝ => f (x + b • d)) (Set.Ioi 0) a

theorem exactLineSearchStep_rescale_iff {f : E → ℝ} {x d : E} {a scale : ℝ}
    (hs : 0 < scale) :
    ExactLineSearchStep f x (scale • d) (a / scale) ↔ ExactLineSearchStep f x d a := by
  constructor
  · rintro ⟨ha, hmin⟩
    refine ⟨(div_pos_iff_of_pos_right hs).mp ha, ?_⟩
    intro b hb
    have h := hmin (div_pos hb hs)
    change f (x + (a / scale) • (scale • d)) ≤
      f (x + (b / scale) • (scale • d)) at h
    change f (x + a • d) ≤ f (x + b • d)
    simpa only [rescaled_step x d a hs.ne', rescaled_step x d b hs.ne'] using h
  · rintro ⟨ha, hmin⟩
    refine ⟨div_pos ha hs, ?_⟩
    intro b hb
    have h := hmin (mul_pos hb hs)
    change f (x + a • d) ≤ f (x + (b * scale) • d) at h
    change f (x + (a / scale) • (scale • d)) ≤ f (x + b • (scale • d))
    rw [rescaled_step x d a hs.ne', smul_smul]
    exact h

theorem armijo_rescale_iff {f : E → ℝ} {g : E → E} {x d : E} {a c scale : ℝ}
    (hs : 0 < scale) :
    Armijo f g x (scale • d) (a / scale) c ↔ Armijo f g x d a c := by
  have hterm : c * (a / scale) * inner (𝕜 := ℝ) (g x) (scale • d) =
      c * a * inner (𝕜 := ℝ) (g x) d := by
    rw [inner_smul_right]
    calc
      c * (a / scale) * (scale * inner (𝕜 := ℝ) (g x) d) =
          c * ((a / scale) * scale) * inner (𝕜 := ℝ) (g x) d := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hs.ne']
  simp only [Armijo, div_pos_iff_of_pos_right hs, rescaled_step x d a hs.ne', hterm]

end YAND
