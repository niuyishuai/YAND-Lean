import YAND.Analysis.RadialRoot
open Filter Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadraticTaylorKernel_root_zero {f : E → ℝ} (θ : E)
    (hH : fderiv ℝ (fderiv ℝ f) 0 θ θ = 1) {R : ℝ} (hR : 0 < R)
    (he : quadraticTaylorKernel f 0 (R • θ) = 1) : R = Real.sqrt 2 := by
  rw [quadraticTaylorKernel_zero_smul, hH] at he
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine root constructed on an open parameter neighborhood has the manuscript's coefficient. -/
theorem radialRoot_hasDerivAt {f : E → ℝ} (hf : ContDiffAt ℝ 3 f 0) (θ : E)
    (hH : fderiv ℝ (fderiv ℝ f) 0 θ θ = 1)
    {U : Set (ℝ × E)} (hU : IsOpen U) (h0 : ((0 : ℝ), θ) ∈ U)
    {ρ : (ℝ × E) → ℝ} (hρ : ContDiffOn ℝ 1 ρ U) (hR : 0 < ρ (0, θ))
    (he : ∀ p ∈ U, quadraticTaylorKernel f p.1 (ρ p • p.2) = 1) :
    HasDerivAt (fun s : ℝ => ρ (s, θ))
      (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3) 0 := by
  have hp : ContDiffAt ℝ 1 (fun s : ℝ => (s, θ)) 0 := by fun_prop
  have hr := (((hρ.contDiffAt (hU.mem_nhds h0)).comp (0 : ℝ) hp).differentiableAt
    (by norm_num)).hasDerivAt
  have hroot : (fun s : ℝ => quadraticTaylorKernel f s (ρ (s, θ) • θ)) =ᶠ[𝓝 0]
      fun _ => 1 := by
    filter_upwards [hp.continuousAt (hU.mem_nhds h0)] with s hs
    exact he (s, θ) hs
  have hR2 : (ρ (0, θ)) ^ 2 = 2 := by
    have hh := he (0, θ) h0
    rw [quadraticTaylorKernel_zero_smul, hH] at hh
    nlinarith
  have hd := quadraticRadius_root_derivative hf θ hH hr hR hR2 hroot
  convert! hr using 1
  simpa only [Function.comp_def] using hd.symm

end YAND
