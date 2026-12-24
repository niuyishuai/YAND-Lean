import YAND
import Mathlib.Algebra.Order.Star.Real

open Module Matrix
open scoped InnerProductSpace ContDiff Matrix
namespace QuadraticValidation
open YAND

theorem theorem31 (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Paper.QuadraticAffineNormalClaim ι E :=
  Paper.quadratic_affine_normal ι E

theorem currentCorollary32 (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Paper.QuadraticExactStepClaim ι E :=
  Paper.quadratic_exact_step ι E

theorem anisotropicTranslatedEllipse :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
    let A := M.toEuclideanLin.toContinuousLinearMap
    let b : EuclideanSpace ℝ (Fin 2) := !₂[2, -3]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let f := quadraticPotential A b 7
    ∃ hg : A x + b ≠ 0, ∃ a : ℝ, 0 < a ∧
      ExactRayStep f x (analyticAffineDirection f x (A x + b) (ι := Fin 1) (by simp) hg) a ∧
      x + a • analyticAffineDirection f x (A x + b) (ι := Fin 1) (by simp) hg = !₂[-1, 3 / 5] := by
  intro M A b x f
  have hM : M.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hsym := matrixPosDef_operator_symmetric hM
  have hpos := matrixPosDef_operator_strict hM
  have hg : A x + b ≠ 0 := by
    intro he
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    norm_num [A, M, x, b, Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct] at hz
  obtain ⟨hm, hu, a, ha, hex, he, _⟩ :=
    Paper.quadratic_exact_step (Fin 1) (EuclideanSpace ℝ (Fin 2))
      A hsym hpos b 7 x (by simp) hg
  refine ⟨hg, a, ha, hex, he.trans ?_⟩
  apply (positiveOperatorEquiv A hpos).injective
  rw [map_neg, (positiveOperatorEquiv A hpos).apply_symm_apply]
  change -b = A !₂[-1, 3 / 5]
  ext i
  fin_cases i <;> norm_num [A, M, b, Matrix.toEuclideanLin, Matrix.toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

#print axioms theorem31
#print axioms currentCorollary32
#print axioms anisotropicTranslatedEllipse
end QuadraticValidation
