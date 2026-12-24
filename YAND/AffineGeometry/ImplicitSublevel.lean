import YAND.AffineGeometry.ImplicitGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A positive normal differential determines the actual sublevel side of the implicit graph. -/
theorem exists_normalAligned_sublevelGraph {f : E × ℝ → ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hq : 0 < q)
    (hD : fderiv ℝ f 0 = q • ContinuousLinearMap.snd ℝ E ℝ) :
    ∃ ψ : E → ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ 3 ψ 0 ∧ fderiv ℝ ψ 0 = 0 ∧
      (∀ᶠ u in 𝓝 0, f (u, ψ u) = f 0) ∧
      ∀ᶠ p : E × ℝ in 𝓝 0, f p ≤ f 0 ↔ p.2 ≤ ψ p.1 := by
  obtain ⟨ψ, hψ0, hψ, hDψ, he, _⟩ :=
    exists_normalAligned_implicitGraph hf (by norm_num) hq.ne' hD
  change ψ 0 = 0 at hψ0
  change ContDiffAt ℝ 3 ψ 0 at hψ
  change fderiv ℝ ψ 0 = 0 at hDψ
  change ∀ᶠ u in 𝓝 0, f (u, ψ u) = f 0 at he
  have hC : ContinuousAt (fun p : E × ℝ => fderiv ℝ f p (0, 1)) 0 :=
    (hf.fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hq0 : 0 < fderiv ℝ f 0 (0, 1) := by simpa [hD] using hq
  have hp : ∀ᶠ p : E × ℝ in 𝓝 0, 0 < fderiv ℝ f p (0, 1) :=
    hC.eventually (Ioi_mem_nhds hq0)
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp (hp.and (hf.eventually (by norm_num)))
  have hbox (u : E) (hu : ‖u‖ < δ) (t : ℝ) (ht : |t| < δ) :
      0 < fderiv ℝ f (u, t) (0, 1) ∧ ContDiffAt ℝ 3 f (u, t) := by
    apply hlocal
    simpa only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using max_lt hu ht
  have hderiv (u : E) (hu : ‖u‖ < δ) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt (fun a : ℝ => f (u, a)) (fderiv ℝ f (u, t) (0, 1)) t := by
    exact ((hbox u hu t (abs_lt.mpr ht)).2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
  have hmono (u : E) (hu : ‖u‖ < δ) : StrictMonoOn (fun t : ℝ => f (u, t)) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      exact (hderiv u hu t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (-δ) δ := interior_subset ht
      rw [(hderiv u hu t ht').deriv]
      exact (hbox u hu t (abs_lt.mpr ht')).1
  have hψnear : ∀ᶠ u : E in 𝓝 0, |ψ u| < δ := by
    have h := hψ.continuousAt.eventually (Metric.ball_mem_nhds (ψ 0) hδ)
    simpa only [mem_ball, hψ0, dist_zero_right, Real.norm_eq_abs] using h
  have huf : ∀ᶠ p : E × ℝ in 𝓝 0, ‖p.1‖ < δ := by
    have h := (continuousAt_fst : ContinuousAt (Prod.fst : E × ℝ → E) 0).eventually
      (Metric.ball_mem_nhds (0 : E) hδ)
    simpa only [mem_ball, dist_zero_right] using h
  have htf : ∀ᶠ p : E × ℝ in 𝓝 0, |p.2| < δ := by
    have h := (continuousAt_snd : ContinuousAt (Prod.snd : E × ℝ → ℝ) 0).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hδ)
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using h
  refine ⟨ψ, hψ0, hψ, hDψ, he, ?_⟩
  have hfst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 0) (𝓝 0) := continuousAt_fst
  filter_upwards [huf, htf, hfst.eventually hψnear,
    hfst.eventually he] with p hu ht hψp hep
  rw [← hep]
  exact (hmono p.1 hu).le_iff_le (abs_lt.mp ht) (abs_lt.mp hψp)

end YAND
