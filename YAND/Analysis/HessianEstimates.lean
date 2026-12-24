import YAND.Analysis.HessianOperator
import YAND.AffineGeometry.TangentThirdOperator
import Mathlib.Analysis.Calculus.MeanValue

open Set InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem hessianOperator_hasFDerivAt {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (hessianOperator f) (thirdHessianOperator f x) x := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := h1.fderiv_right (by norm_num)
  exact (toDual ℝ E).symm.toLinearIsometry.postcomp.toContinuousLinearMap.hasFDerivAt.comp x
    (h2.differentiableAt (by norm_num)).hasFDerivAt

theorem hessian_difference_le {f : E → ℝ} {s : Set E} {B : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 3 f x)
    (hB : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B)
    (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖hessianOperator f y - hessianOperator f x‖ ≤ B * ‖y - x‖ := by
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hessianOperator_hasFDerivAt (hf z hz)).hasFDerivWithinAt)
    (fun z hz => by rw [thirdHessianOperator_norm]; exact hB z hz) hx hy

theorem gradient_difference_le {f : E → ℝ} {s : Set E} {M : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hM : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖gradient f y - gradient f x‖ ≤ M * ‖y - x‖ := by
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (gradient_hasFDerivAt_hessian (hf z hz)).hasFDerivWithinAt)
    (fun z hz => by rw [hessianOperator_norm]; exact hM z hz) hx hy

/-- A genuine second-order gradient remainder, with the Hessian evaluated at the new point. -/
theorem gradient_linearization_error_le {f : E → ℝ} {s : Set E} {B : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 3 f x)
    (hB : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B)
    (hB0 : 0 ≤ B) (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖gradient f y - gradient f x - hessianOperator f y (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
  have hseg := hs.segment_subset hx hy
  have hd : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt (gradient f) (hessianOperator f z) (segment ℝ x y) z := by
    intro z hz
    exact (gradient_hasFDerivAt_hessian ((hf z (hseg hz)).of_le (by norm_num))).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ x y,
      ‖hessianOperator f z - hessianOperator f y‖ ≤ B * ‖y - x‖ := by
    intro z hz
    apply (hessian_difference_le hf hB hs hy (hseg hz)).trans
    apply mul_le_mul_of_nonneg_left _ hB0
    have hz' : z ∈ segment ℝ y x := by simpa [segment_symm] using hz
    simpa only [norm_sub_rev] using norm_sub_le_of_mem_segment hz'
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [pow_two, mul_assoc] using hh

end YAND
