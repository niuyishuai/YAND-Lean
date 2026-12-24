import YAND.Paper.GlobalClaims
import YAND.Convergence.PL

namespace YAND.Paper

theorem armijo_pl_rate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ArmijoPLRateClaim E := by
  intro f g L x d initial ratio c lower T μ hf hLip hL hbdd ha hr _hr1 hc hc1 hμ hμL hPL h
  dsimp only
  have hb : ∀ z, sInf (Set.range f) ≤ f z := fun z => csInf_le hbdd ⟨z, rfl⟩
  have hp : HasPL f g (sInf (Set.range f)) μ := hPL
  refine ⟨?_, fun k hk => hp.eq_lower_of_stationary hb hμ hk,
    fun hgap => h.pl_rate hf hLip hL ha hr hc hc1 hb hgap hμ hμL hp⟩
  intro hgap k
  have hz := hf.eq_zero_of_eq_lower_bound hLip hL hb (x 0) hgap
  have hx : x k = x 0 := by simpa using h.stationary_tail hz k
  exact ⟨hx, hx ▸ hgap⟩

end YAND.Paper
