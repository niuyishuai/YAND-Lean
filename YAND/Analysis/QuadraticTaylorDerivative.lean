import YAND.Analysis.QuadraticTaylorRegularity
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scale derivative of the actual Taylor kernel comes from the third Fréchet derivative. -/
theorem quadraticTaylorKernel_hasDerivAt_scale_zero_on {f : E → ℝ} (y : E)
    {V : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ 3 f V) (h0 : (0 : E) ∈ V)
    {U : Set ℝ} (hU : IsOpen U) (hU0 : (0 : ℝ) ∈ U)
    {S : Set ℝ} (hS : IsOpen S) (hSI : uIcc (0 : ℝ) 1 ⊆ S)
    (hm : ∀ s ∈ U, ∀ t ∈ S, t • (s • y) ∈ V) :
    HasDerivAt (fun s => quadraticTaylorKernel f s y)
      ((1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 y y y) 0 := by
  have hD : ContDiffOn ℝ 2 (fderiv ℝ f) V :=
    hf.fderiv_of_isOpen hV (by norm_num)
  have hH : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) V :=
    hD.fderiv_of_isOpen hV (by norm_num)
  have hx : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.2 • (q.1 • y)) (U ×ˢ S) := by fun_prop
  have ha : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ => fderiv ℝ (fderiv ℝ f) (q.2 • (q.1 • y))) (U ×ˢ S) :=
    hH.comp hx (fun q hq => hm q.1 hq.1 q.2 hq.2)
  have hb : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ => fderiv ℝ (fderiv ℝ f) (q.2 • (q.1 • y)) y y) (U ×ˢ S) :=
    (ha.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hG : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ => (1 - q.2) * fderiv ℝ (fderiv ℝ f) (q.2 • (q.1 • y)) y y)
      (U ×ˢ S) := (contDiffOn_const.sub contDiffOn_snd).mul hb
  have hi := hasDerivAt_parametricIntegral
    (fun (s t : ℝ) => (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (s • y)) y y)
    U hU 0 1 S hS hSI 0 hU0 hG
  have hdH := ((hH.contDiffAt (hV.mem_nhds h0)).differentiableAt (by norm_num)).hasFDerivAt
  have hd (t : ℝ) : deriv (fun s : ℝ =>
      (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (s • y)) y y) 0 =
      (t - t ^ 2) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 y y y := by
    have hp : HasDerivAt (fun s : ℝ => t • (s • y)) (t • y) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const y).const_smul t using 1
      · funext s
        rfl
      · simp only [one_smul]
    have hh := (hdH.comp_hasDerivAt_of_eq 0 hp (by simp)).clm_apply (hasDerivAt_const 0 y)
    have hh2 := (hh.clm_apply (hasDerivAt_const 0 y)).const_mul (1 - t)
    have hh3 : HasDerivAt (fun s : ℝ =>
        (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (s • y)) y y)
        ((t - t ^ 2) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 y y y) 0 := by
      convert hh2 using 1 <;> simp [map_smul, smul_apply, smul_eq_mul]
      ring
    exact hh3.deriv
  have hI : (∫ t in (0 : ℝ)..1,
      deriv (fun s : ℝ => (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (s • y)) y y) 0) =
      (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 y y y := by
    simp_rw [hd]
    rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t : ℝ => t ^ 2)
      (continuous_id.intervalIntegrable 0 1) ((continuous_id.pow 2).intervalIntegrable 0 1)]
    norm_num
  rw [hI] at hi
  unfold quadraticTaylorKernel
  exact hi

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- C³ at the origin supplies the parameter tube needed for the scale derivative. -/
theorem quadraticTaylorKernel_hasDerivAt_scale_zero {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (y : E) :
    HasDerivAt (fun s => quadraticTaylorKernel f s y)
      ((1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 y y y) 0 := by
  obtain ⟨V, hlocal, hV, h0⟩ := eventually_nhds_iff.mp (hf.eventually (by norm_num))
  have hF : ContDiffOn ℝ 3 f V := fun x hx => (hlocal x hx).contDiffWithinAt
  let W : Set (ℝ × ℝ) := {q | q.2 • (q.1 • y) ∈ V}
  have hW : IsOpen W := hV.preimage (by fun_prop)
  have hsub : ({0} : Set ℝ) ×ˢ uIcc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    rcases hs with rfl
    simpa only [W, mem_ofPred_eq, zero_smul, smul_zero] using h0
  obtain ⟨U, S, hU, hS, h0U, hIS, hUS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hW hsub
  exact quadraticTaylorKernel_hasDerivAt_scale_zero_on y hV hF h0 hU
    (h0U (mem_singleton (0 : ℝ))) hS hIS
    (fun s hs t ht => by change (s, t) ∈ W; exact hUS ⟨hs, ht⟩)

theorem quadraticTaylorKernel_zero_smul (f : E → ℝ) (r : ℝ) (y : E) :
    quadraticTaylorKernel f 0 (r • y) =
      (1 / 2 : ℝ) * r ^ 2 * fderiv ℝ (fderiv ℝ f) 0 y y := by
  rw [quadraticTaylorKernel_zero]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The exact radial derivative of the zero-scale quadratic section. -/
theorem quadraticTaylorKernel_hasDerivAt_radius_zero (f : E → ℝ) (r : ℝ) (y : E) :
    HasDerivAt (fun a : ℝ => quadraticTaylorKernel f 0 (a • y))
      (r * fderiv ℝ (fderiv ℝ f) 0 y y) r := by
  simp only [quadraticTaylorKernel_zero_smul]
  convert (((hasDerivAt_id r).pow 2).const_mul (1 / 2 : ℝ)).mul_const
    (fderiv ℝ (fderiv ℝ f) 0 y y) using 1 <;> simp

end YAND
