import YAND.Paper.GlobalClaims
import YAND.Convergence.GlobalArmijo

namespace YAND.Paper

theorem armijo_global (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ArmijoGlobalClaim E := by
  classical
  intro f g L x d initial ratio c lower T hf hLip hL hbdd ha hr _hr1 hc hc1 h
  by_cases hstop : ∃ k, g (x k) = 0
  · obtain ⟨k, hk⟩ := hstop
    exact Or.inl ⟨k, hk, h.stationary_tail hk⟩
  · have hn : ∀ k, g (x k) ≠ 0 := by simpa only [not_exists] using hstop
    obtain ⟨hs, hz, hv, hcluster⟩ := h.global_convergence hf hLip hL ha hr hc hc1 hbdd
    exact Or.inr ⟨hn, strictAnti_nat_of_succ_lt (fun k => h.strict_decrease (hn k)),
      hv, hs, hz, hcluster, h.exists_stationary_cluster hf hLip hL ha hr hc hc1 hbdd⟩

theorem armijo_run_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ArmijoRunExistenceClaim E := by
  intro f g direction trial L ratio c lower T x0 hf hLip hL ha hr hr1 hc hc1 hn hd hi
  exact exists_normalizedArmijoRun hf hLip hL ha hr hr1 hc hc1 direction trial hn hd hi x0

end YAND.Paper
