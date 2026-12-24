import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The three implicit-Hessian corrections have trace factor `dimension + 2`. -/
theorem trace_implicitHessian_correction {H : Matrix ι ι ℝ}
    (hH : IsUnit H.det) (hs : H.IsSymm) (m : ι → ℝ) (k : ι) :
    trace (H⁻¹ * (m k • H + vecMulVec (H *ᵥ Pi.single k 1) m +
      vecMulVec m (H *ᵥ Pi.single k 1))) = (Fintype.card ι + 2) * m k := by
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hH,
    Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hH, Matrix.one_mulVec]
  simp only [trace_add, trace_smul, trace_one, trace_vecMulVec, smul_eq_mul,
    single_dotProduct, one_mul]
  rw [hs.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH,
    Matrix.one_mulVec, single_dotProduct, one_mul]
  ring

theorem negInv_smul_matrix_left_inverse {H : Matrix ι ι ℝ} {q : ℝ}
    (hH : IsUnit H.det) (hq : q ≠ 0) :
    ((-q) • H⁻¹) * ((-q⁻¹) • H) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hH]
  simp [hq]

/-- Contraction of the full third implicit derivative, without a positivity restriction on H. -/
theorem trace_implicitHessian_third {H : Matrix ι ι ℝ} {q : ℝ}
    (hH : IsUnit H.det) (hq : q ≠ 0) (hs : H.IsSymm)
    (T : Matrix ι ι ℝ) (m : ι → ℝ) (k : ι) :
    trace (((-q⁻¹) • H)⁻¹ *
      ((-q⁻¹) • T + (q⁻¹)^2 • (m k • H + vecMulVec (H *ᵥ Pi.single k 1) m +
        vecMulVec m (H *ᵥ Pi.single k 1)))) =
      trace (H⁻¹ * T) - (Fintype.card ι + 2) * m k / q := by
  rw [Matrix.inv_eq_left_inv (negInv_smul_matrix_left_inverse hH hq)]
  rw [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [trace_add, trace_smul, smul_eq_mul,
    trace_implicitHessian_correction hH hs m k]
  field_simp
  ring

end YAND
