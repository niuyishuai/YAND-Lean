import YAND.Analysis.HessianEstimates
import YAND.AffineGeometry.ScaledNewtonBound

open Set Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem newtonDirection_error_bound {f : E → ℝ} {s : Set E} {z x : E} {m B : ℝ}
    (hf : ∀ y ∈ s, ContDiffAt ℝ 3 f y)
    (hB : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ B)
    (hm : 0 < m) (hB0 : 0 ≤ B) (hs : Convex ℝ s) (hz : z ∈ s) (hx : x ∈ s)
    (hg : gradient f z = 0)
    (hH : ∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) :
    ‖(x - z) + newtonDirection f x‖ ≤ B / m * ‖x - z‖ ^ 2 := by
  have hco : ∀ u : E, m * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫_ℝ := by
    intro u
    rw [hessianOperator_inner]
    exact hH u
  let Q := positiveOperatorEquiv (hessianOperator f x) (coercive_operator_strict _ hm hco)
  have hQ : Q.toContinuousLinearMap = hessianOperator f x := rfl
  have hh : Q.symm (hessianOperator f x (x - z)) = x - z := Q.symm_apply_apply _
  have he : (x - z) + newtonDirection f x =
      -(Q.symm (gradient f x - hessianOperator f x (x - z))) := by
    rw [newtonDirection_eq f x Q hQ, map_sub, hh]
    module
  have hr := gradient_linearization_error_le hf hB hB0 hs hz hx
  rw [hg, sub_zero] at hr
  rw [he, norm_neg]
  calc
    _ ≤ m⁻¹ * ‖gradient f x - hessianOperator f x (x - z)‖ :=
      coercive_inverse_norm_apply_le Q hm hco _
    _ ≤ m⁻¹ * (B * ‖x - z‖ ^ 2) := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hm.le)
    _ = _ := by ring

/-- The scaled affine vector differs from Newton by a distance-squared term on the actual regular region. -/
theorem scaledAffineDirection_distance_error {f : E → ℝ} {s : Set E} {z x : E} {m M B : ℝ}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ∀ y ∈ s, ContDiffAt ℝ 3 f y)
    (hM : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (hB : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ B)
    (hm : 0 < m) (hB0 : 0 ≤ B) (hs : Convex ℝ s) (hz : z ∈ s) (hx : x ∈ s)
    (hg : gradient f z = 0)
    (hH : ∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) :
    ‖scaledAffineDirection f hdim x - newtonDirection f x‖ ≤
      (Fintype.card ι * B * M ^ 2 / ((Fintype.card ι + 2) * m ^ 3)) * ‖x - z‖ ^ 2 := by
  have hgrad := gradient_difference_le (fun y hy => (hf y hy).of_le (by norm_num)) hM hs hz hx
  rw [hg, sub_zero] at hgrad
  have hnonneg : 0 ≤ M * ‖x - z‖ := (norm_nonneg _).trans hgrad
  have hsq := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hgrad
  have hb := scaledAffineDirection_error_bound f x hdim (hf x hx) hm hH
  apply hb.trans
  calc
    _ ≤ Fintype.card ι * B * (M * ‖x - z‖) ^ 2 / ((Fintype.card ι + 2) * m ^ 3) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB x hx) (by positivity)) hsq
        (sq_nonneg _) (mul_nonneg (by positivity) hB0)
    _ = _ := by ring

theorem scaledAffineDirection_local_error {f : E → ℝ} {s : Set E} {z x : E} {m M B : ℝ}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ∀ y ∈ s, ContDiffAt ℝ 3 f y)
    (hM : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (hB : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ B)
    (hm : 0 < m) (hB0 : 0 ≤ B) (hs : Convex ℝ s) (hz : z ∈ s) (hx : x ∈ s)
    (hg : gradient f z = 0)
    (hH : ∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) :
    ‖(x - z) + scaledAffineDirection f hdim x‖ ≤
      (B / m + Fintype.card ι * B * M ^ 2 / ((Fintype.card ι + 2) * m ^ 3)) * ‖x - z‖ ^ 2 := by
  have hn := newtonDirection_error_bound hf hB hm hB0 hs hz hx hg hH
  have hp := scaledAffineDirection_distance_error hdim hf hM hB hm hB0 hs hz hx hg hH
  calc
    _ = ‖((x - z) + newtonDirection f x) + (scaledAffineDirection f hdim x - newtonDirection f x)‖ := by
      congr 1
      abel
    _ ≤ ‖(x - z) + newtonDirection f x‖ + ‖scaledAffineDirection f hdim x - newtonDirection f x‖ := norm_add_le _ _
    _ ≤ _ := by simpa only [add_mul] using add_le_add hn hp

end YAND
