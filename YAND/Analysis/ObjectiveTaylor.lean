import YAND.Analysis.HessianEstimates
import YAND.AffineGeometry.QuadraticPotential

open Set InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem gradient_linearization_at_base_le {f : E → ℝ} {s : Set E} {B : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 3 f x)
    (hB : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B)
    (hB0 : 0 ≤ B) (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖gradient f y - gradient f x - hessianOperator f x (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
  have hh := gradient_linearization_error_le hf hB hB0 hs hy hx
  have he : gradient f y - gradient f x - hessianOperator f x (y - x) =
      -(gradient f x - gradient f y - hessianOperator f x (x - y)) := by
    rw [← neg_sub x y, map_neg]
    abel
  rw [he, norm_neg]
  simpa only [norm_sub_rev] using hh

/-- A genuine multivariate second-order Taylor estimate, uniform on a convex C³ region. -/
theorem objective_second_order_remainder_le {f : E → ℝ} {s : Set E} {B : ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 3 f x)
    (hB : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B)
    (hB0 : 0 ≤ B) (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ -
      (1 / 2 : ℝ) * ⟪hessianOperator f x (y - x), y - x⟫_ℝ| ≤ B * ‖y - x‖ ^ 3 := by
  let A := hessianOperator f x
  have hA : A.toLinearMap.IsSymmetric := hessianOperator_symmetric ((hf x hx).of_le (by norm_num))
  let q := fun u : E => quadraticPotential A 0 0 (u - x)
  have hdq : ∀ u : E, HasFDerivAt q (innerSL ℝ (A (u - x))) u := by
    intro u
    have hh := (quadraticPotential_hasFDerivAt A hA 0 0 (u - x)).comp u
      ((hasFDerivAt_id u).sub_const x)
    convert! hh using 1
    simp
  have hseg := hs.segment_subset hx hy
  have hd : ∀ u ∈ segment ℝ x y, HasFDerivWithinAt (fun u => f u - q u)
      (innerSL ℝ (gradient f u) - innerSL ℝ (A (u - x))) (segment ℝ x y) u := by
    intro u hu
    exact ((gradient_hasFDerivAt ((hf u (hseg hu)).differentiableAt (by norm_num))).sub (hdq u)).hasFDerivWithinAt
  have hb : ∀ u ∈ segment ℝ x y,
      ‖(innerSL ℝ (gradient f u) - innerSL ℝ (A (u - x))) - innerSL ℝ (gradient f x)‖ ≤ B * ‖y - x‖ ^ 2 := by
    intro u hu
    rw [← map_sub, ← map_sub, innerSL_apply_norm]
    have he : gradient f u - A (u - x) - gradient f x =
        gradient f u - gradient f x - A (u - x) := by abel
    rw [he]
    apply (gradient_linearization_at_base_le hf hB hB0 hs hx (hseg hu)).trans
    apply mul_le_mul_of_nonneg_left _ hB0
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_sub_le_of_mem_segment hu)
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hq : q x = 0 := by simp [q, quadraticPotential]
  rw [hq, sub_zero, innerSL_apply_apply] at hh
  change |f y - q y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ _ at hh
  have hqy : q y = (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ := by
    simp only [q, quadraticPotential, inner_zero_left, add_zero]
    rw [real_inner_comm (y - x) (A (y - x))]
  rw [hqy] at hh
  calc
    _ = |f y - (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ - f x - ⟪gradient f x, y - x⟫_ℝ| := by
      congr 1
      dsimp [A]
      ring
    _ ≤ B * ‖y - x‖ ^ 2 * ‖y - x‖ := hh
    _ = _ := by ring

end YAND
