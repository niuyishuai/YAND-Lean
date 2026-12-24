import YAND.Paper.WolfeClaims
import YAND.Convergence.Wolfe
import YAND.Convergence.WolfeExistence

namespace YAND.Paper
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem angle_bound : AngleClaim E := by
  intro g t T hg _hT ht hb
  obtain ⟨hn, hs⟩ := direction_bounds_of_tangent hg ht hb
  exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _,
    descentCosine_eq _ _, angleConstant_pos T, descentCosine_lower hg hn hs,
    angle_bound_of_normalization hn hs⟩

theorem strongWolfe_global : StrongWolfeGlobalClaim E := by
  intro f g L x d t c₁ c₂ T _hf hLip hL hb hc₁ _h₁₂ hc₂ _hT hstop hstep hdir ht hbound
  have hnorm (k : ℕ) (hk : g (x k) ≠ 0) :
      inner (𝕜 := ℝ) (g (x k)) (d k) = -‖g (x k)‖ ∧ ‖d k‖^2 ≤ 1+T^2 := by
    rw [hdir k hk]
    exact direction_bounds_of_tangent hk (ht k hk) (hbound k hk)
  have hd (k : ℕ) (hk : g (x k) ≠ 0) : IsDescentDirection g (x k) (d k) := by
    change inner (𝕜 := ℝ) (g (x k)) (d k) < 0
    rw [(hnorm k hk).1]
    exact neg_neg_of_pos (norm_pos_iff.mpr hk)
  have hr : WolfeRun f g x d c₁ c₂ := by
    refine ⟨hstop, ?_, hd⟩
    intro k hk
    obtain ⟨a, ha, hx⟩ := hstep k hk
    exact ⟨a, ha.toWolfe (hd k hk), hx⟩
  have ha (k : ℕ) (hk : g (x k) ≠ 0) :
      1 / Real.sqrt (1+T^2) ≤ descentCosine (g (x k)) (d k) :=
    descentCosine_lower hk (hnorm k hk).1 (hnorm k hk).2
  exact ⟨ha, hr.global_convergence hLip hL hc₁ hc₂ (angleConstant_pos T) ha hb⟩

theorem strongWolfe_run_exists : StrongWolfeRunExistenceClaim E := by
  intro f g direction L c₁ c₂ x0 hf hLip hL hb hc₁ h₁₂ hc₂ hd
  exact exists_strongWolfeRun hf hLip hL hb hc₁ h₁₂ hc₂ direction hd x0

end YAND.Paper
