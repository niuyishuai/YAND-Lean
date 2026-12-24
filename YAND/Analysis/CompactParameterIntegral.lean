import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint C¹ near a compact slice gives differentiation under its finite measure integral.
The uniform derivative bound and common parameter neighborhood are constructed. -/
theorem hasDerivAt_integral_compactSlice
    {K : Set E} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (G : ℝ × E → F) {U : Set (ℝ × E)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 G U) {a : ℝ} (ha : {a} ×ˢ K ⊆ U) :
    HasDerivAt (fun s : ℝ => ∫ θ : K, G (s, (θ : E)) ∂μ)
      (∫ θ : K, fderiv ℝ G (a, (θ : E)) (1, 0) ∂μ) a := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D : ℝ × E → F := fun p => fderiv ℝ G p (1, 0)
  have hD : ContinuousOn D U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hDa : ContinuousOn (fun θ : E => D (a, θ)) K :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ => ha ⟨mem_singleton a, hθ⟩)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hDa
  let V := U ∩ (fun p : ℝ × E => ‖D p‖) ⁻¹' Iio (B + 1)
  have hV : IsOpen V := hD.norm.isOpen_inter_preimage hU isOpen_Iio
  have hKV : {a} ×ˢ K ⊆ V := by
    rintro ⟨s, θ⟩ ⟨hs, hθ⟩
    rcases hs with rfl
    exact ⟨ha ⟨rfl, hθ⟩, (hB θ hθ).trans_lt (lt_add_one B)⟩
  obtain ⟨W, T, hW, _, haW, hKT, hWT⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV hKV
  have hasW : a ∈ W := haW (mem_singleton a)
  have hmem (s : ℝ) (hs : s ∈ W) (θ : K) : (s, (θ : E)) ∈ U :=
    (hWT ⟨hs, hKT θ.property⟩).1
  have hbound (s : ℝ) (hs : s ∈ W) (θ : K) : ‖D (s, (θ : E))‖ ≤ B + 1 :=
    (hWT ⟨hs, hKT θ.property⟩).2.le
  have hFc (s : ℝ) (hs : s ∈ W) : Continuous (fun θ : K => G (s, (θ : E))) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (hmem s hs)
  have hDc : Continuous (fun θ : K => D (a, (θ : E))) :=
    hD.comp_continuous (continuous_const.prodMk continuous_subtype_val) (hmem a hasW)
  have hdiff (s : ℝ) (hs : s ∈ W) (θ : K) :
      HasDerivAt (fun t : ℝ => G (t, (θ : E))) (D (s, (θ : E))) s := by
    have h := (hF.contDiffAt (hU.mem_nhds (hmem s hs θ))).differentiableAt (by norm_num)
    simpa only [D, Function.comp_def, id_eq] using h.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (θ : E)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s θ => G (s, (θ : E)))
    (F' := fun s θ => D (s, (θ : E))) (bound := fun _ => B + 1)
    (hW.mem_nhds hasW)
    (by filter_upwards [hW.mem_nhds hasW] with s hs; exact (hFc s hs).aestronglyMeasurable)
    ((hFc a hasW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hDc.aestronglyMeasurable
    (ae_of_all μ (fun θ s hs => hbound s hs θ)) (integrable_const _)
    (ae_of_all μ (fun θ s hs => hdiff s hs θ))).2

/-- The same compact integral derivative, identified with supplied pointwise actual derivatives. -/
theorem hasDerivAt_integral_compactSlice_of_hasDerivAt
    {K : Set E} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (G : ℝ × E → F) {U : Set (ℝ × E)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) {a : ℝ} (ha : {a} ×ˢ K ⊆ U)
    (v : K → F) (hv : ∀ θ : K, HasDerivAt (fun s : ℝ => G (s, (θ : E))) (v θ) a) :
    HasDerivAt (fun s : ℝ => ∫ θ : K, G (s, (θ : E)) ∂μ) (∫ θ, v θ ∂μ) a := by
  have h := hasDerivAt_integral_compactSlice hK μ G hU hG ha
  have heq : (∫ θ : K, fderiv ℝ G (a, (θ : E)) (1, 0) ∂μ) = ∫ θ, v θ ∂μ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro θ
    have hmem : (a, (θ : E)) ∈ U := ha ⟨mem_singleton a, θ.property⟩
    have hd := (hG.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    have hc : HasDerivAt (fun s : ℝ => G (s, (θ : E)))
        (fderiv ℝ G (a, (θ : E)) (1, 0)) a := by
      simpa only [Function.comp_def, id_eq] using hd.hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a (θ : E)))
    exact hc.unique (hv θ)
  rwa [heq] at h

end YAND

