import YAND

open Matrix
open scoped Matrix Matrix.Norms.Elementwise
namespace MatrixCalculusValidation

theorem jacobiFrechet (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    fderiv ℝ Matrix.det A B = Matrix.trace (Matrix.adjugate A * B) :=
  YAND.MatrixCalculus.fderiv_det_apply A B



/-- No invertibility is smuggled into the adjugate form of Jacobi's formula. -/
theorem singularDetDerivative :
    fderiv ℝ Matrix.det (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0; 0, 0] = 1 := by
  rw [YAND.MatrixCalculus.fderiv_det_apply]
  norm_num [Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]


end MatrixCalculusValidation

#print axioms MatrixCalculusValidation.jacobiFrechet
#print axioms MatrixCalculusValidation.singularDetDerivative
