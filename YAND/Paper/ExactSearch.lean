import YAND.Paper.ExactClaims
import YAND.Convergence.ExactSearch
import YAND.Paper.PL

namespace YAND.Paper

theorem exact_decrease (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ExactDecreaseClaim E := by
  intro f g L x d T a hf hLip hL hg hn hb ha hm
  have hs : ExactRayStep f x d a := ⟨ha, hm⟩
  have hd : IsDescentDirection g x d := by
    change inner (𝕜 := ℝ) (g x) d < 0
    rw [hn]; exact neg_neg_of_pos (norm_pos_iff.mpr hg)
  exact ⟨hs.positive hf hLip hL hd, hs.normalized_decrease hf hLip hL hg hn hb⟩

theorem exact_pl_rate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ExactPLRateClaim E := by
  intro f g L x d T μ hf hLip hL hbdd hμ hμL hPL h
  dsimp only
  have hb : ∀ z, sInf (Set.range f) ≤ f z := fun z => csInf_le hbdd ⟨z, rfl⟩
  have hp : HasPL f g (sInf (Set.range f)) μ := hPL
  obtain ⟨hρ, hstep, hgeom⟩ := h.pl_rate hf hLip hL hμ hμL hp
  refine ⟨hρ, hstep, hgeom, ?_, ?_, ?_⟩
  · intro hz k
    have hg := hf.eq_zero_of_eq_lower_bound hLip hL hb (x 0) hz
    simpa using h.stationary_tail hg k
  · intro k hk
    exact ⟨hp.eq_lower_of_stationary hb hμ hk, h.stationary_tail hk⟩
  · intro he
    have h0 := hstep 0
    rw [he] at h0
    have hz : f (x 1) = sInf (Set.range f) := by simpa using le_antisymm (by linarith : f (x 1) ≤ _) (hb (x 1))
    exact ⟨hz, h.stationary_tail (hf.eq_zero_of_eq_lower_bound hLip hL hb (x 1) hz)⟩

theorem exact_comparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ExactComparisonClaim E := by
  refine ⟨armijo_pl_rate E, exact_pl_rate E, ?_⟩
  intro L μ lower T G hL hμ ha hG
  exact ⟨fun c hc hc2 => mul_le_mul_of_nonneg_left
      (armijoConstant_le_half hL ha hG hc hc2) (by positivity),
    exact_armijo_rate_comparison hL hμ ha hG⟩

end YAND.Paper
