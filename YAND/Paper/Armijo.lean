import YAND.Paper.Claims
import YAND.Convergence.Armijo

/-! Verification of the independent Lemma 7.4 target. -/

namespace YAND.Paper

/-- Lemma 7.4, including finite first acceptance and both capped bounds. -/
theorem armijo_lemma (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ArmijoLemmaClaim E := by
  intro f g L x d initial ratio c hf hLip hL hd hi hr hr1 hc hc1
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hr0 : 0 < ratio := by linarith
  refine ⟨exists_firstArmijoIndex_of_smooth hf hLip hLr hd hi hr0 hr1 hc hc1, ?_⟩
  intro m hm
  exact hm.smooth_bounds hf hLip hLr hd hi hr

end YAND.Paper
