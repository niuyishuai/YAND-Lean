import YAND.Core.HybridRun
import YAND.Convergence.RatioArmijo
import YAND.AffineGeometry.SublevelTangent
import YAND.Analysis.InverseQuadratic

open Set Module Filter
open scoped InnerProductSpace ContDiff Topology
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem HybridArmijoRun.uniform_decrease {f : E → ℝ}
    {hdim : finrank ℝ E = Fintype.card ι + 1} {initial ratio c mu T G : ℝ} {L : NNReal}
    {x : ℕ → E} (h : HybridArmijoRun f hdim initial ratio c x)
    (hf : ∀ z, ContDiffAt ℝ 2 f z) (hc : StrongConvexOn univ mu f) (hm : 0 < mu)
    (hLip : LipschitzWith L (gradient f)) (hL : 0 < (L : ℝ))
    (hi : 0 < initial) (hr : 0 < ratio) (hs : 0 < c) (hG : 0 < G)
    (hgb : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (htb : ∀ k (hg : gradient f (x k) ≠ 0),
      ‖analyticAffineDirection f (x k) (gradient f (x k)) hdim hg‖ ^ 2 ≤ 1 + T ^ 2)
    (k : ℕ) : hybridArmijoConstant L c initial ratio T G * ‖gradient f (x k)‖ ^ 2 ≤
      f (x k) - f (x (k + 1)) := by
  have hgf : HasGradientFieldOn f (gradient f) univ := fun z _ =>
    gradient_hasFDerivAt ((hf z).differentiableAt (by norm_num))
  by_cases hg : gradient f (x k) = 0
  · simp [h.stopped k hg, hg]
  by_cases ht : UnitAffineAccepted f hdim c (x k)
  · have ha := strongConvex_newton_decrement_lower hf hc hm hLip hL (x k)
    have hh := mul_le_mul_of_nonneg_left ha hs.le
    have hk := mul_le_mul_of_nonneg_right
      (show hybridArmijoConstant L c initial ratio T G ≤ c / L from min_le_left _ _)
      (sq_nonneg ‖gradient f (x k)‖)
    rw [h.unit k ht]
    change f (x k + scaledAffineDirection f hdim (x k)) ≤ _ at ht
    calc
      _ ≤ (c / L) * ‖gradient f (x k)‖ ^ 2 := hk
      _ = c * (‖gradient f (x k)‖ ^ 2 / L) := by ring
      _ ≤ c * ⟪gradient f (x k), (hessianOperator f (x k)).inverse (gradient f (x k))⟫_ℝ := hh
      _ ≤ _ := by linarith
  · obtain ⟨m, hm', hx⟩ := h.fallback k hg ht
    have hh := (hm'.normalized_ratio_bounds hgf hLip hL hi hr hg
      (analyticAffineDirection_inner f (x k) (gradient f (x k)) hdim hg)
      (htb k hg) hG (hgb k)).2
    rw [← hx] at hh
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hh

theorem HybridArmijoRun.global_rate {f : E → ℝ}
    {hdim : finrank ℝ E = Fintype.card ι + 1} {initial ratio c mu : ℝ} {L : NNReal}
    {x : ℕ → E} (h : HybridArmijoRun f hdim initial ratio c x)
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f) (hm : 0 < mu)
    (hLip : LipschitzWith L (gradient f)) (hi : 0 < initial) (hr : 0 < ratio)
    (hs : 0 < c) (hs2 : c < 1 / 2) {z : E} (hz : ∀ y, f z ≤ f y) :
    ∃ G T : ℝ, 0 < G ∧ 0 ≤ T ∧
      (∀ y, f y ≤ f (x 0) → ‖gradient f y‖ ≤ G ∧ ∀ hg : gradient f y ≠ 0,
        ‖analyticAffineDirection f y (gradient f y) hdim hg‖ ^ 2 ≤ 1 + T ^ 2) ∧
      let kap := hybridArmijoConstant L c initial ratio T G
      (0 < 2 * mu * kap ∧ 2 * mu * kap < 1) ∧
      (∀ k, kap * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) ∧
      (∀ k, f (x (k + 1)) - f z ≤ (1 - 2 * mu * kap) * (f (x k) - f z)) ∧
      (∀ k, f (x k) - f z ≤ (1 - 2 * mu * kap) ^ k * (f (x 0) - f z)) ∧
      (∀ k, ‖x k - z‖ ^ 2 ≤ (2 / mu) * (f (x 0) - f z) * (1 - 2 * mu * kap) ^ k) ∧
      Tendsto x atTop (𝓝 z) := by
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℝ E by rw [hdim]; omega)
  have hf2 : ∀ y, ContDiffAt ℝ 2 f y := fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)
  have hgf : HasGradientFieldOn f (gradient f) univ := fun y _ =>
    gradient_hasFDerivAt ((hf2 y).differentiableAt (by norm_num))
  have hmL := strongConvex_smooth_constants hf2 hc hLip
  have hL := hm.trans_le hmL
  have ha : ∀ y, 0 ≤ ⟪gradient f y, (hessianOperator f y).inverse (gradient f y)⟫_ℝ := by
    intro y
    exact (div_nonneg (sq_nonneg _) hL.le).trans
      (strongConvex_newton_decrement_lower hf2 hc hm hLip hL y)
  have hsub (k : ℕ) : f (x k) ≤ f (x 0) := h.antitone hs.le ha (Nat.zero_le k)
  obtain ⟨G, B, hG, _hB, hb⟩ := exists_sublevel_derivative_bounds hf hc hm (x 0)
  obtain ⟨T, hT, ht⟩ := exists_sublevel_tangent_bound hdim hf hc hm hLip (x 0)
  let kap := hybridArmijoConstant L c initial ratio T G
  have hk : 0 < kap := hybridArmijoConstant_pos hL hs (by linarith) hi hr hG
  have hrate := hybridArmijo_rate_bounds (T := T) hL hs hs2 hi hr hG hm hmL
  have hdec (k : ℕ) : kap * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) :=
    h.uniform_decrease hf2 hc hm hLip hL hi hr hs hG
      (fun j => (hb (x j) (hsub j)).1) (fun j hg => (ht (x j) (hsub j) hg).2) k
  have hPL := hgf.strong_convex_pl hc hm z
  have hstep (k : ℕ) : f (x (k + 1)) - f z ≤ (1 - 2 * mu * kap) * (f (x k) - f z) := by
    have hp := mul_le_mul_of_nonneg_left (hPL (x k)) hk.le
    nlinarith [hdec k]
  have hr0 : 0 ≤ 1 - 2 * mu * kap := by linarith [hrate.2]
  have hr1 : 1 - 2 * mu * kap < 1 := by linarith [hrate.1]
  have hgeom (k : ℕ) : f (x k) - f z ≤ (1 - 2 * mu * kap) ^ k * (f (x 0) - f z) :=
    le_geom (u := fun j => f (x j) - f z) hr0 k (fun j _ => hstep j)
  have hpoint (k : ℕ) : ‖x k - z‖ ^ 2 ≤ (2 / mu) * (f (x 0) - f z) * (1 - 2 * mu * kap) ^ k := by
    have hg := hgf.strong_convex_gap hc (hgf.zero_at_min hz) (x k)
    calc
      _ ≤ (2 * (f (x k) - f z)) / mu := (le_div_iff₀ hm).mpr (by nlinarith)
      _ ≤ (2 * ((1 - 2 * mu * kap) ^ k * (f (x 0) - f z))) / mu :=
        div_le_div_of_nonneg_right (by linarith [hgeom k]) hm.le
      _ = _ := by ring
  have hC : 0 ≤ (2 / mu) * (f (x 0) - f z) := mul_nonneg (by positivity) (sub_nonneg.mpr (hz _))
  exact ⟨G, T, hG, hT, fun y hy => ⟨(hb y hy).1, fun hg => (ht y hy hg).2⟩,
    hrate, hdec, hstep, hgeom, hpoint,
    tendsto_iff_norm_sub_tendsto_zero.mpr (norm_tendsto_zero_of_sq_le_geometric hC hr0 hr1 hpoint)⟩

end YAND
