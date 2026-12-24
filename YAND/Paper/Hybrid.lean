import YAND.Paper.HybridClaims
import YAND.Convergence.HybridGlobal
import YAND.Convergence.HybridLocal

open Set Module Filter
open scoped ContDiff Topology InnerProductSpace
namespace YAND.Paper
set_option maxSynthPendingDepth 10

theorem hybrid_armijo (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    HybridArmijoClaim ι E := by
  intro f mu L hdim hf hc hm hLip initial ratio c hi hr hr1 hs hs2 x0
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℝ E by rw [hdim]; omega)
  have hf2 : ∀ y, ContDiffAt ℝ 2 f y := fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)
  have hgf : HasGradientFieldOn f (gradient f) univ := fun y _ =>
    gradient_hasFDerivAt ((hf2 y).differentiableAt (by norm_num))
  have hL := hm.trans_le (strongConvex_smooth_constants hf2 hc hLip)
  refine ⟨exists_hybridArmijoRun hdim hgf hLip hL hi hr hr1 hs (by linarith) x0, ?_⟩
  obtain ⟨z, hz, huniq⟩ := hgf.exists_unique_min hc hm
  have hgz := hgf.zero_at_min hz
  refine ⟨z, hz, huniq, hgz, ?_⟩
  intro x hx hrun
  refine ⟨?_, ?_⟩
  · intro k hk
    have he : x k = z := hgf.strong_convex_eq_min hc hm hz
      ((hgf.strong_convex_pl hc hm z).eq_lower_of_stationary hz hm hk)
    exact ⟨he, fun j => (hrun.stationary_tail hk j).trans he⟩
  · obtain ⟨G, T, hG, hT, hb, hrate, hdec, hstep, hgeom, hpoint, hlim⟩ :=
      hrun.global_rate hf hc hm hLip hi hr hs hs2 hz
    have hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u := by
      intro u hu
      exact (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le
        (strongConvex_hessian_lower hf2 hc z u)
    refine ⟨G, T, hG, hT, ?_, hrate, hdec, hstep, ?_, ?_, hlim,
      hrun.eventually_unit_quadratic hf.contDiffAt hgz hpos hs2 hlim⟩
    · simpa [hx] using hb
    · simpa [hx] using hgeom
    · simpa [hx] using hpoint

end YAND.Paper
