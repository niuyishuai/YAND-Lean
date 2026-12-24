import YAND.AffineGeometry.Jacobi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Determinant-power calculus for affine-normal formulas. -/

open Matrix
open scoped Matrix.Norms.Elementwise

namespace YAND.MatrixCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hasDerivAt_abs_det_rpow_of_entries
    (G : ℝ → Matrix ι ι ℝ) (G' : Matrix ι ι ℝ) (t p : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t)
    (hunit : IsUnit (G t).det) :
    HasDerivAt (fun s => |(G s).det| ^ p)
      (p * |(G t).det| ^ p * trace ((G t)⁻¹ * G')) t := by
  have hd := hasDerivAt_det_eq_det_mul_trace_inv_mul G G' t hG hunit
  have ha : HasDerivAt (fun s => |(G s).det|)
      (|(G t).det| * trace ((G t)⁻¹ * G')) t := by
    convert (hasDerivAt_abs hunit.ne_zero).comp t hd using 1 <;>
      simp only [Function.comp_def, ← mul_assoc, sign_mul_self]
  have hp := ha.rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hunit.ne_zero))
  have he : (|(G t).det| * trace ((G t)⁻¹ * G')) * p * |(G t).det|^(p-1) =
      p * |(G t).det| ^ p * trace ((G t)⁻¹ * G') := by
    rw [Real.rpow_sub_one (abs_ne_zero.mpr hunit.ne_zero)]
    field_simp [abs_ne_zero.mpr hunit.ne_zero]
  simpa only [he] using hp

theorem differentiableAt_abs_det_rpow (A : Matrix ι ι ℝ) (p : ℝ)
    (hunit : IsUnit A.det) : DifferentiableAt ℝ (fun C : Matrix ι ι ℝ => |C.det| ^ p) A := by
  have hd := (contDiff_det (𝕜 := ℝ) (n := 1)).differentiable (by simp) A
  convert (hd.abs hunit.ne_zero).rpow_const (p := p)
    (Or.inl (abs_ne_zero.mpr hunit.ne_zero)) using 1
  rfl

theorem fderiv_abs_det_rpow_apply (A B : Matrix ι ι ℝ) (p : ℝ)
    (hunit : IsUnit A.det) :
    fderiv ℝ (fun C : Matrix ι ι ℝ => |C.det| ^ p) A B =
      p * |A.det| ^ p * trace (A⁻¹ * B) := by
  have hline : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
  have hc := (differentiableAt_abs_det_rpow A p hunit).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have hd := hasDerivAt_abs_det_rpow_of_entries (fun t : ℝ => A + t • B) B 0 p
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hline i) j) (by simpa using hunit)
  exact (hc.unique hd).trans (by simp)

end YAND.MatrixCalculus

