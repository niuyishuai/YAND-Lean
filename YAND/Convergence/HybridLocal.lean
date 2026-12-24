import YAND.Core.HybridRun
import YAND.Convergence.LocalArmijo

open Set Module Filter
open scoped ContDiff Topology InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem HybridArmijoRun.eventually_unit_quadratic {f : E → ℝ}
    {hdim : finrank ℝ E = Fintype.card ι + 1} {initial ratio c : ℝ} {x : ℕ → E} {z : E}
    (h : HybridArmijoRun f hdim initial ratio c x)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u)
    (hs2 : c < 1 / 2) (ht : Tendsto x atTop (𝓝 z)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k, N ≤ k →
      UnitAffineAccepted f hdim c (x k) ∧
      x (k + 1) = x k + scaledAffineDirection f hdim (x k) ∧
      ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2 := by
  obtain ⟨r, C, D, hr, hC, _hD, he⟩ := scaledAffineDirection_exists_local_estimates hdim hf hg hpos
  have hu : ∀ᶠ k in atTop, UnitAffineAccepted f hdim c (x k) :=
    ht.eventually (scaledAffineDirection_eventually_unit_decrease hdim hf hg hpos hs2)
  have hb : ∀ᶠ k in atTop, x k ∈ Metric.ball z r := ht.eventually (Metric.ball_mem_nhds z hr)
  have hh : ∀ᶠ k in atTop, UnitAffineAccepted f hdim c (x k) ∧
      x (k + 1) = x k + scaledAffineDirection f hdim (x k) ∧
      ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2 := by
    filter_upwards [hu, hb] with k hk hball
    refine ⟨hk, h.unit k hk, ?_⟩
    rw [h.unit k hk]
    have hq := (he (x k) hball).2.1
    convert hq using 1
    congr 1
    abel
  exact ⟨C, hC, eventually_atTop.mp hh⟩

end YAND
