import YAND.AffineGeometry.QuadraticPotential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Module
open scoped InnerProductSpace
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The matrix inverse is the coordinate expression of the genuine inverse map. -/
theorem continuousLinearEquiv_inverse_matrix (b : Basis ι ℝ E) (Q : E ≃L[ℝ] E) :
    LinearMap.toMatrix b b Q.symm.toLinearMap = (LinearMap.toMatrix b b Q.toLinearMap)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← LinearMap.toMatrix_comp b b b]
  have h : Q.symm.toLinearMap.comp Q.toLinearMap = LinearMap.id := by
    ext u
    exact Q.symm_apply_apply u
  rw [h, LinearMap.toMatrix_id]

theorem coercive_operator_strict (A : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) :
    ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ := by
  intro u hu
  exact lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hu))) (hA u)

end YAND
