import YAND.Paper.Claims
import YAND.Convergence.GradientBounds

/-! Gradient bounds used in the proof of Theorem 7.5. -/

namespace YAND.Paper

/-- The three gradient-bound obligations, with genuine smoothness and a lower bound. -/
theorem gradient_bounds (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    GradientBoundsClaim E := by
  intro f g L fstar hf hLip hL hlower
  exact ⟨hf.norm_sq_le_gap hLip hL hlower,
    hf.norm_le_initial_gap_sqrt hLip hL hlower,
    hf.eq_zero_of_eq_lower_bound hLip hL hlower⟩

end YAND.Paper
