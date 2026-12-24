import YAND.Analysis.MonotoneGraph
open Filter Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compact parameter data produce a common open domain for the actual monotone implicit root. -/
theorem exists_contDiffOn_root_near_compact
    {K : Set E} (hK : IsCompact K) {F : E × ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ x ∈ K, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (x, t))
    (hd : ∀ x ∈ K, ∀ t ∈ Icc a b, fderiv ℝ F (x, t) (0, 1) < 0)
    (ha : ∀ x ∈ K, 0 < F (x, a)) (hb : ∀ x ∈ K, F (x, b) < 0) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ 1 g U ∧
        (∀ x ∈ U, g x ∈ Ioo a b ∧ F (x, g x) = 0) ∧
        ∀ x ∈ U, ∀ t ∈ Icc a b,
          (F (x, t) = 0 ↔ t = g x) ∧
          (0 ≤ F (x, t) ↔ t ≤ g x) ∧ (0 < F (x, t) ↔ t < g x) := by
  let W : Set (E × ℝ) := {p | ContDiffAt ℝ 1 F p ∧ fderiv ℝ F p (0, 1) < 0}
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hcont : ContinuousAt (fun q : E × ℝ => fderiv ℝ F q (0, 1)) p :=
      (hp.1.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    filter_upwards [hp.1.eventually (by norm_num), hcont (Iio_mem_nhds hp.2)] with q hq hneg
    exact ⟨hq, hneg⟩
  have hsub : K ×ˢ Icc a b ⊆ W := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hF x hx t ht, hd x hx t ht⟩
  obtain ⟨U, S, hU, hS, hKU, hIS, hUS⟩ :=
    generalized_tube_lemma hK isCompact_Icc hW hsub
  have hl (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiffAt ℝ 1 F (x, t) ∧ fderiv ℝ F (x, t) (0, 1) < 0 :=
    hUS ⟨hx, hIS ht⟩
  let Z : Set E := {x | x ∈ U ∧ 0 < F (x, a) ∧ F (x, b) < 0}
  have hZ : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hca : ContinuousAt (fun y : E => F (y, a)) x :=
      (hl x hx.1 a ⟨le_rfl, hab.le⟩).1.continuousAt.comp (f := fun y : E => (y, a))
        (continuousAt_id.prodMk continuousAt_const)
    have hcb : ContinuousAt (fun y : E => F (y, b)) x :=
      (hl x hx.1 b ⟨hab.le, le_rfl⟩).1.continuousAt.comp (f := fun y : E => (y, b))
        (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hU.mem_nhds hx.1, hca (Ioi_mem_nhds hx.2.1), hcb (Iio_mem_nhds hx.2.2)]
      with y hy hya hyb
    exact ⟨hy, hya, hyb⟩
  have hKZ : K ⊆ Z := fun x hx => ⟨hKU hx, ha x hx, hb x hx⟩
  refine ⟨Z, hZ, hKZ, ?_⟩
  apply exists_contDiffOn_implicit_graph_of_deriv_neg (n := 1) (by norm_num) hZ hab
  · intro p hp
    exact (hl p.1 hp.1.1 p.2 (Ioo_subset_Icc_self hp.2)).1.contDiffWithinAt
  · intro x hx t ht
    exact ((hl x hx.1 t ht).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · intro x hx t ht
    have hft := ((hl x hx.1 t (Ioo_subset_Icc_self ht)).1.differentiableAt
      (by norm_num)).hasFDerivAt
    have hd' : HasDerivAt (fun s : ℝ => F (x, s))
        (fderiv ℝ F (x, t) (0, 1)) t :=
      hft.comp_hasDerivAt_of_eq t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)) rfl
    rw [hd'.deriv]
    exact (hl x hx.1 t (Ioo_subset_Icc_self ht)).2
  · exact fun x hx => hx.2.1
  · exact fun x hx => hx.2.2

end YAND
