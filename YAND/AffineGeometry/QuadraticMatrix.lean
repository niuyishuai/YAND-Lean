import YAND.AffineGeometry.QuadraticPotential
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix
open scoped InnerProductSpace
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixPosDef_operator_symmetric {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M.toEuclideanLin.toContinuousLinearMap.toLinearMap.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian

theorem matrixPosDef_operator_strict {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) :
    0 < ⟪M.toEuclideanLin.toContinuousLinearMap x, x⟫_ℝ := by
  have hx' : WithLp.ofLp x ≠ 0 := by
    intro he
    apply hx
    ext i
    exact congrFun he i
  have hp := hM.dotProduct_mulVec_pos hx'
  change 0 < ⟪M.toEuclideanLin x, x⟫_ℝ
  rw [real_inner_comm]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct_comm] using hp

theorem quadraticPotential_matrix_expression (M : Matrix ι ι ℝ)
    (b x : EuclideanSpace ℝ ι) (c : ℝ) :
    quadraticPotential M.toEuclideanLin.toContinuousLinearMap b c x =
      (1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ M *ᵥ WithLp.ofLp x) +
        WithLp.ofLp b ⬝ᵥ WithLp.ofLp x + c := by
  simp only [quadraticPotential, EuclideanSpace.inner_eq_star_dotProduct,
    LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm]

end YAND
