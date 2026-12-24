import YAND.AffineGeometry.ParametricGluing
import Mathlib.Topology.Order.IntermediateValue

open Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace AffineTransversal
variable {L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)}

noncomputable def neg (t : AffineTransversal L) : AffineTransversal L :=
  t.change (-1) (by norm_num) 0

omit [DecidableEq ι] in
@[simp] theorem neg_vector (t : AffineTransversal L) : t.neg.vector = -t.vector := by
  simp [neg, change]

omit [DecidableEq ι] in
@[simp] theorem neg_conormal (t : AffineTransversal L) (w : (ι ⊕ Unit) → ℝ) :
    t.neg.conormal w = -t.conormal w := by
  simpa only [div_neg, div_one] using t.conormal_change t.neg (a := -1) (by norm_num) 0
    (by simp) w

end AffineTransversal

theorem transversalFrameMatrix_det_neg
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ) :
    (transversalFrameMatrix L (-ξ)).det = -(transversalFrameMatrix L ξ).det := by
  simpa using transversalFrameMatrix_det_change L ξ (-1) 0

theorem parametricFundamentalMatrix_neg
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) :
    parametricFundamentalMatrix t.neg = -parametricFundamentalMatrix t := by
  change parametricFundamentalMatrix (t.change (-1) (by norm_num) 0) = _
  rw [parametricFundamentalMatrix_change]
  simp

omit [DecidableEq ι] in
theorem transversalConnectionAt_neg
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (u : ι → ℝ) :
    transversalConnectionAt t.neg (fun y => -ξ y) u = transversalConnectionAt t ξ u := by
  change t.neg.conormal (fderiv ℝ (fun y => -ξ y) x u) = _
  rw [fderiv_fun_neg, AffineTransversal.neg_conormal]
  simp only [_root_.neg_apply, map_neg, neg_neg]
  rfl

/-- Blaschke conditions with volume density but without a chosen transversal orientation. -/
def IsUnorientedBlaschkeFieldOn
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
    (ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ ξ x ∧ ∃ t : AffineTransversal (fderiv ℝ X x),
    t.vector = ξ x ∧ |(transversalFrameMatrix (fderiv ℝ X x) t.vector).det| =
      Real.sqrt |(parametricFundamentalMatrix t).det| ∧
    ∀ u, transversalConnectionAt t ξ u = 0

theorem IsParametricBlaschkeFieldOn.unoriented
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hξ : IsParametricBlaschkeFieldOn X U ξ) : IsUnorientedBlaschkeFieldOn X U ξ := by
  intro x hx
  obtain ⟨hd, t, ht, hp, hv, hτ⟩ := hξ x hx
  exact ⟨hd, t, ht, by rwa [abs_of_pos hp], hτ⟩

theorem IsUnorientedBlaschkeFieldOn.neg
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hξ : IsUnorientedBlaschkeFieldOn X U ξ) :
    IsUnorientedBlaschkeFieldOn X U (fun y => -ξ y) := by
  intro x hx
  obtain ⟨hd, t, ht, hv, hτ⟩ := hξ x hx
  refine ⟨hd.neg, t.neg, by simp [ht], ?_, ?_⟩
  · rw [AffineTransversal.neg_vector, transversalFrameMatrix_det_neg, abs_neg,
      parametricFundamentalMatrix_neg, Matrix.det_neg, abs_mul, abs_pow]
    simpa using hv
  · intro u
    rw [transversalConnectionAt_neg]
    exact hτ u

theorem IsUnorientedBlaschkeFieldOn.oriented
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hξ : IsUnorientedBlaschkeFieldOn X U ξ)
    (hp : ∀ x ∈ U, 0 < (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) :
    IsParametricBlaschkeFieldOn X U ξ := by
  intro x hx
  obtain ⟨hd, t, ht, hv, hτ⟩ := hξ x hx
  have hp' : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det := by rw [ht]; exact hp x hx
  exact ⟨hd, t, ht, hp', by rwa [abs_of_pos hp'] at hv, hτ⟩

theorem IsUnorientedBlaschkeFieldOn.volume_ne_zero
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hξ : IsUnorientedBlaschkeFieldOn X U ξ) {x : ι → ℝ} (hx : x ∈ U) :
    (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det ≠ 0 := by
  obtain ⟨_, t, ht, _, _⟩ := hξ x hx
  rw [← ht]
  exact (transversalFrameMatrix_det_isUnit _ t).ne_zero

theorem IsUnorientedBlaschkeFieldOn.volume_continuousOn
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hξ : IsUnorientedBlaschkeFieldOn X U ξ) (hU : IsOpen U)
    (hX : ContDiffOn ℝ 2 X U) :
    ContinuousOn (fun x => (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) U := by
  have hc : ContinuousOn ξ U := fun x hx => (hξ x hx).1.continuousAt.continuousWithinAt
  intro x hx
  have hξ0 : ContDiffAt ℝ 0 ξ x := contDiffAt_zero.2 ⟨U, hU.mem_nhds hx, hc⟩
  have hL : ContDiffAt ℝ 0 (fderiv ℝ X) x :=
    (hX.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_num)
  exact ((MatrixCalculus.contDiff_det (ι := ι ⊕ Unit) (𝕜 := ℝ) (R := ℝ) (n := 0)).contDiffAt.comp x
    (transversalFrameMatrix_contDiffAt 0 hL hξ0)).continuousAt.continuousWithinAt

theorem continuous_nonzero_sign_on_preconnected
    {E : Type*} [TopologicalSpace E] {U : Set E} {f : E → ℝ}
    (hU : IsPreconnected U) (hf : ContinuousOn f U) (hn : ∀ x ∈ U, f x ≠ 0) :
    (∀ x ∈ U, 0 < f x) ∨ (∀ x ∈ U, f x < 0) := by
  by_cases hp : ∀ x ∈ U, 0 < f x
  · exact Or.inl hp
  · right
    push Not at hp
    obtain ⟨a, ha, hfa⟩ := hp
    intro b hb
    by_contra hfb
    obtain ⟨z, hz, he⟩ := hU.intermediate_value ha hb hf
      (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨hfa, le_of_not_gt hfb⟩)
    exact hn z hz he

/-- On a connected patch, an un-oriented normalized field is either the positive field or its negative. -/
theorem unorientedBlaschke_eq_or_neg
    {X ξ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hξ : IsUnorientedBlaschkeFieldOn X U ξ) (hη : IsParametricBlaschkeFieldOn X U η)
    (hU : IsOpen U) (hconn : IsPreconnected U) (hX : ContDiffOn ℝ 2 X U) :
    Set.EqOn ξ η U ∨ Set.EqOn ξ (fun x => -η x) U := by
  obtain hp | hn := continuous_nonzero_sign_on_preconnected hconn
    (hξ.volume_continuousOn hU hX) (fun _ hx => hξ.volume_ne_zero hx)
  · exact Or.inl ((hξ.oriented hp).unique hη hU hX)
  · right
    have hneg : IsParametricBlaschkeFieldOn X U (fun x => -ξ x) :=
      hξ.neg.oriented (fun x hx => by rw [transversalFrameMatrix_det_neg]; exact neg_pos.mpr (hn x hx))
    have he := hneg.unique hη hU hX
    intro x hx
    have h := congrArg Neg.neg (he hx)
    simpa only [neg_neg] using h

theorem IsParametricBlaschkeFieldOn.ne_neg_at
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) {x : ι → ℝ} (hx : x ∈ U) :
    η x ≠ -η x := by
  obtain ⟨_, t, ht, _, _, _⟩ := hη x hx
  intro he
  have h := congrArg t.conormal he
  rw [← ht, map_neg, AffineTransversal.conormal_vector] at h
  norm_num at h

end YAND
