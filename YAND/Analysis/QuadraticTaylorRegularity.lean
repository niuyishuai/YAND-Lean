import YAND.Analysis.QuadraticTaylorKernel
import YAND.Analysis.ParametricIntervalIntegral
open MeasureTheory Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted actual Hessian is C¹ on the parameter tube. -/
theorem contDiffOn_quadraticTaylorIntegrand {f : E → ℝ}
    {V : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ 3 f V)
    {U : Set (ℝ × E)} {S : Set ℝ}
    (hm : ∀ p ∈ U, ∀ t ∈ S, t • (p.1 • p.2) ∈ V) :
    ContDiffOn ℝ 1 (fun q : (ℝ × E) × ℝ =>
      (1 - q.2) * fderiv ℝ (fderiv ℝ f) (q.2 • (q.1.1 • q.1.2)) q.1.2 q.1.2)
      (U ×ˢ S) := by
  have hD : ContDiffOn ℝ 2 (fderiv ℝ f) V :=
    hf.fderiv_of_isOpen hV (by norm_num)
  have hH : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) V :=
    hD.fderiv_of_isOpen hV (by norm_num)
  have hx : ContDiffOn ℝ 1 (fun q : (ℝ × E) × ℝ => q.2 • (q.1.1 • q.1.2)) (U ×ˢ S) := by
    fun_prop
  have ha : ContDiffOn ℝ 1
      (fun q : (ℝ × E) × ℝ => fderiv ℝ (fderiv ℝ f) (q.2 • (q.1.1 • q.1.2)))
      (U ×ˢ S) := hH.comp hx (fun q hq => hm q.1 hq.1 q.2 hq.2)
  have hy : ContDiffOn ℝ 1 (fun q : (ℝ × E) × ℝ => q.1.2) (U ×ˢ S) := by fun_prop
  have hb : ContDiffOn ℝ 1
      (fun q : (ℝ × E) × ℝ => fderiv ℝ (fderiv ℝ f) (q.2 • (q.1.1 • q.1.2)) q.1.2 q.1.2)
      (U ×ˢ S) := (ha.clm_apply hy).clm_apply hy
  have hg : ContDiffOn ℝ 1
      (fun q : (ℝ × E) × ℝ =>
        (1 - q.2) * fderiv ℝ (fderiv ℝ f) (q.2 • (q.1.1 • q.1.2)) q.1.2 q.1.2)
      (U ×ˢ S) := (contDiffOn_const.sub contDiffOn_snd).mul hb
  exact hg

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The integral rescaling retains exactly the C¹ regularity supplied by a C³ function. -/
theorem contDiffOn_quadraticTaylorKernel {f : E → ℝ}
    {V : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ 3 f V)
    {U : Set (ℝ × E)} (hU : IsOpen U) {S : Set ℝ} (hS : IsOpen S)
    (hSI : uIcc (0 : ℝ) 1 ⊆ S)
    (hm : ∀ p ∈ U, ∀ t ∈ S, t • (p.1 • p.2) ∈ V) :
    ContDiffOn ℝ 1 (fun p : ℝ × E => quadraticTaylorKernel f p.1 p.2) U := by
  unfold quadraticTaylorKernel
  exact contDiffOn_one_parametricIntegral (E := ℝ × E) (F := ℝ)
    (fun (p : ℝ × E) (t : ℝ) =>
      (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (p.1 • p.2)) p.2 p.2)
    U hU 0 1 S hS hSI (contDiffOn_quadraticTaylorIntegrand hV hf hm)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local C³ at the origin suffices for the actual rescaling to be C¹ at zero scale. -/
theorem contDiffAt_quadraticTaylorKernel_zero {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (y : E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E => quadraticTaylorKernel f p.1 p.2) (0, y) := by
  obtain ⟨V, hlocal, hV, h0⟩ := eventually_nhds_iff.mp (hf.eventually (by norm_num))
  have hF : ContDiffOn ℝ 3 f V := fun x hx => (hlocal x hx).contDiffWithinAt
  let W : Set ((ℝ × E) × ℝ) := {q | q.2 • (q.1.1 • q.1.2) ∈ V}
  have hW : IsOpen W := hV.preimage (by fun_prop)
  have hsub : ({(0, y)} : Set (ℝ × E)) ×ˢ uIcc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨p, t⟩ ⟨hp, _⟩
    rcases hp with rfl
    simpa only [W, mem_ofPred_eq, zero_smul, smul_zero] using h0
  obtain ⟨U, S, hU, hS, hpU, hIS, hUS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hW hsub
  exact (contDiffOn_quadraticTaylorKernel hV hF hU hS hIS
    (fun p hp t ht => by change (p, t) ∈ W; exact hUS ⟨hp, ht⟩)).contDiffAt
      (hU.mem_nhds (hpU (mem_singleton (0, y))))

end YAND
