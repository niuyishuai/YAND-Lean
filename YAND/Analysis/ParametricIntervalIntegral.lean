import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
/-
Adapted from qinz1yang/differential-geometry, commit
788efe97894474c032de6dfb1289d515f613d15a, Apache-2.0.
See LICENSE and NOTICE in the repository root. Selected local C1 interval-integral chain only.
Target Lean/Mathlib 4.34.1; source snapshot remains unchanged.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem paramInt_tube
    (G : E × ℝ → F) (U : Set E) (hU : IsOpen U)
    (a b : ℝ) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc a b ⊆ S)
    (x₀ : E) (hx₀ : x₀ ∈ U) (hG : ContinuousOn G (U ×ˢ S)) :
    ∃ C : ℝ, ∀ᶠ x in nhds x₀, ∀ t ∈ Ι a b, ‖G (x, t)‖ ≤ C := by
  have hslice : ContinuousOn (fun t : ℝ ↦ ‖G (x₀, t)‖) (Set.uIcc a b) := by
    exact hG.norm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hx₀, hSI ht⟩)
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hslice
  let C : ℝ := B + 1
  have hBC : B < C := lt_add_of_pos_right B zero_lt_one
  let V : Set (E × ℝ) := (U ×ˢ S) ∩ (fun p ↦ ‖G p‖) ⁻¹' Set.Iio C
  have hV : IsOpen V := hG.norm.isOpen_inter_preimage (hU.prod hS) isOpen_Iio
  have hsub : ({x₀} : Set E) ×ˢ Set.uIcc a b ⊆ V := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    simp only [Set.mem_singleton_iff] at hx
    subst x
    have hBt : ‖G (x₀, t)‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB t ht
    exact ⟨⟨hx₀, hSI ht⟩, hBt.trans_lt hBC⟩
  obtain ⟨W, T, hW, _hT, hxW, hKT, hWT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hV hsub
  refine ⟨C, ?_⟩
  filter_upwards [hW.mem_nhds (hxW (Set.mem_singleton x₀))] with x hx t ht
  exact (hWT ⟨hx, hKT (Set.uIoc_subset_uIcc ht)⟩).2.le

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem paramInt_slice
    (G : E × ℝ → F) (U : Set E) (hU : IsOpen U)
    (S : Set ℝ) (hS : IsOpen S)
    (hG : ContinuousOn G (U ×ˢ S)) (x : E) (hx : x ∈ U) :
    ContinuousOn (fun t : ℝ ↦ G (x, t)) S := by
  intro t ht
  refine (hG.continuousAt ((hU.prod hS).mem_nhds ⟨hx, ht⟩)).comp_continuousWithinAt ?_
  exact continuousWithinAt_const.prodMk continuousWithinAt_id

omit [CompleteSpace F] in
private theorem paramInt_fderiv
    (G : E × ℝ → F) (U : Set E) (hU : IsOpen U)
    (S : Set ℝ) (hS : IsOpen S)
    (hG : ContDiffOn ℝ 1 G (U ×ˢ S)) :
    ContDiffOn ℝ 0
      (fun p : E × ℝ ↦ fderiv ℝ (fun x : E ↦ G (x, p.2)) p.1)
      (U ×ˢ S) := by
  have hopen : IsOpen (U ×ˢ S) := hU.prod hS
  rw [hopen.contDiffOn_iff] at hG ⊢
  intro p hp
  apply ContDiffAt.fderiv (n := (1 : WithTop ℕ∞)) (m := (0 : WithTop ℕ∞))
  · exact (hG hp).comp _
      (by
        fun_prop : ContDiffAt ℝ 1
          (fun w : (E × ℝ) × E ↦ (w.2, w.1.2)) (p, p.1))
  · fun_prop
  · norm_num

omit [CompleteSpace F] in
theorem hasFDerivAt_paramInt
    (f : E → ℝ → F) (U : Set E) (hU : IsOpen U)
    (a b : ℝ) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc a b ⊆ S) (x₀ : E) (hx₀ : x₀ ∈ U)
    (hf : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2) (U ×ˢ S)) :
    HasFDerivAt (fun x : E ↦ ∫ t in a..b, f x t)
      (∫ t in a..b, fderiv ℝ (fun y : E ↦ f y t) x₀) x₀ := by
  let G : E × ℝ → F := fun p ↦ f p.1 p.2
  let Gp : E × ℝ → E →L[ℝ] F := fun p ↦
    fderiv ℝ (fun y : E ↦ G (y, p.2)) p.1
  have hfG : ContDiffOn ℝ 1 G (U ×ˢ S) := by
    simpa only [G] using hf
  have hopen : IsOpen (U ×ˢ S) := hU.prod hS
  have hGc : ContinuousOn G (U ×ˢ S) := hf.continuousOn
  have hGp : ContDiffOn ℝ 0 Gp (U ×ˢ S) := by
    simpa only [Gp] using paramInt_fderiv G U hU S hS hfG
  have hGpc : ContinuousOn Gp (U ×ˢ S) := hGp.continuousOn
  obtain ⟨C, hC⟩ := paramInt_tube Gp U hU a b S hS hSI x₀ hx₀ hGpc
  let s : Set E := {x | ∀ t ∈ Ι a b, ‖Gp (x, t)‖ ≤ C} ∩ U
  have hs : s ∈ nhds x₀ := Filter.inter_mem hC (hU.mem_nhds hx₀)
  have hsU : s ⊆ U := Set.inter_subset_right
  have hI : ∀ t ∈ Ι a b, t ∈ S :=
    fun t ht ↦ hSI (Set.uIoc_subset_uIcc ht)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (F := fun x t ↦ G (x, t))
    (F' := fun x t ↦ Gp (x, t)) (bound := fun _ ↦ C)
    (x₀ := x₀) (s := s) (a := a) (b := b) hs
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact ((paramInt_slice G U hU S hS hGc x hx).mono
      (fun t ht ↦ hSI (Set.uIoc_subset_uIcc ht))).aestronglyMeasurable measurableSet_uIoc
  · exact ((paramInt_slice G U hU S hS hGc x₀ hx₀).mono hSI).intervalIntegrable
  · exact ((paramInt_slice Gp U hU S hS hGpc x₀ hx₀).mono
      (fun t ht ↦ hSI (Set.uIoc_subset_uIcc ht))).aestronglyMeasurable measurableSet_uIoc
  · rw [ae_restrict_iff' measurableSet_uIoc]
    exact ae_of_all _ fun t ht x hx ↦ hx.1 t ht
  · exact intervalIntegrable_const
  · rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht x hx ↦ ?_
    have hmem : ((x, t) : E × ℝ) ∈ U ×ˢ S := ⟨hsU hx, hI t ht⟩
    have hAt : ContDiffAt ℝ 1 G (x, t) :=
      hfG.contDiffAt (hopen.mem_nhds hmem)
    have hslice : ContDiffAt ℝ 1 (fun y : E ↦ G (y, t)) x :=
      hAt.comp₂ contDiffAt_id contDiffAt_const
    simpa only [Gp, G] using (hslice.differentiableAt (by norm_num)).hasFDerivAt


end YAND

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval
namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- Joint local continuity on a neighborhood of a compact interval suffices. -/
theorem continuousAt_parametricIntegral
    (G : E × ℝ → F) (U : Set E) (hU : IsOpen U) (a b : ℝ)
    (S : Set ℝ) (hS : IsOpen S) (hSI : uIcc a b ⊆ S)
    (x : E) (hx : x ∈ U) (hG : ContinuousOn G (U ×ˢ S)) :
    ContinuousAt (fun y => ∫ t in a..b, G (y, t)) x := by
  obtain ⟨C, hC⟩ := paramInt_tube G U hU a b S hS hSI x hx hG
  apply intervalIntegral.continuousAt_of_dominated_interval
    (F := fun y t => G (y, t)) (bound := fun _ => C)
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact ((paramInt_slice G U hU S hS hG y hy).mono
      (fun t ht => hSI (uIoc_subset_uIcc ht))).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hC] with y hy
    exact ae_of_all _ (fun t ht => hy t ht)
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun t ht =>
      (hG.continuousAt ((hU.prod hS).mem_nhds ⟨hx, hSI (uIoc_subset_uIcc ht)⟩)).comp
        (continuousAt_id.prodMk continuousAt_const))

/-- A genuine C¹ parameter integral on an open domain, without a global C∞ extension. -/
theorem contDiffOn_one_parametricIntegral
    (f : E → ℝ → F) (U : Set E) (hU : IsOpen U) (a b : ℝ)
    (S : Set ℝ) (hS : IsOpen S) (hSI : uIcc a b ⊆ S)
    (hf : ContDiffOn ℝ 1 (fun p : E × ℝ => f p.1 p.2) (U ×ˢ S)) :
    ContDiffOn ℝ 1 (fun x => ∫ t in a..b, f x t) U := by
  change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) _ U
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx => (hasFDerivAt_paramInt f U hU a b S hS hSI x hx hf).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  let Gp : E × ℝ → E →L[ℝ] F := fun p => fderiv ℝ (fun y => f y p.2) p.1
  have hp : ContinuousOn Gp (U ×ˢ S) :=
    (paramInt_fderiv (fun p : E × ℝ => f p.1 p.2) U hU S hS hf).continuousOn
  intro x hx
  have he : fderiv ℝ (fun y => ∫ t in a..b, f y t) =ᶠ[𝓝 x]
      (fun y => ∫ t in a..b, Gp (y, t)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hasFDerivAt_paramInt f U hU a b S hS hSI y hy hf).fderiv
  exact ((continuousAt_parametricIntegral Gp U hU a b S hS hSI x hx hp).congr_of_eventuallyEq he).continuousWithinAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Scalar-parameter version with the derivative expressed as an actual interval integral. -/
theorem hasDerivAt_parametricIntegral
    (f : ℝ → ℝ → F) (U : Set ℝ) (hU : IsOpen U) (a b : ℝ)
    (S : Set ℝ) (hS : IsOpen S) (hSI : uIcc a b ⊆ S)
    (x : ℝ) (hx : x ∈ U)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) (U ×ˢ S)) :
    HasDerivAt (fun y => ∫ t in a..b, f y t)
      (∫ t in a..b, deriv (fun y => f y t) x) x := by
  have hp := (paramInt_fderiv (fun p : ℝ × ℝ => f p.1 p.2) U hU S hS hf).continuousOn
  have hi : IntervalIntegrable (fun t => fderiv ℝ (fun y => f y t) x) volume a b :=
    ((paramInt_slice _ U hU S hS hp x hx).mono hSI).intervalIntegrable
  have hd := (hasFDerivAt_paramInt f U hU a b S hS hSI x hx hf).hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hi 1] at hd
  exact hd

end YAND
