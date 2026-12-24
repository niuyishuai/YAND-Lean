import YAND
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases

open Matrix
open scoped Matrix.Norms.Elementwise
namespace GraphGeometryValidation

theorem actualGraphDerivative (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (x : E) (hψ : DifferentiableAt ℝ ψ x) :
    HasFDerivAt (fun u => (u, ψ u)) (YAND.graphTangent (fderiv ℝ ψ x)) x ∧
      Function.Injective (YAND.graphTangent (fderiv ℝ ψ x)) :=
  ⟨YAND.hasFDerivAt_graph hψ.hasFDerivAt, YAND.graphTangent_injective _⟩

theorem nonorthogonalDecomposition :
    ∃! q : ℝ × ℝ,
      YAND.graphTangent (2 • ContinuousLinearMap.id ℝ ℝ) q.1 + q.2 • (1, 3) = (5, 9) := by
  apply YAND.graph_transversal_unique
  norm_num

theorem nonorthogonalCoefficient (v c : ℝ)
    (h : YAND.graphTangent (2 • ContinuousLinearMap.id ℝ ℝ) v + c • (1, 3) = (5, 9)) :
    c = -1 := by
  have hc := YAND.graph_transversal_coefficient (2 • ContinuousLinearMap.id ℝ ℝ)
    (ξ := (1, 3)) (by norm_num) h
  norm_num at hc
  exact hc

theorem actualGauss (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (x : E) (hψ : ContDiffAt ℝ 2 ψ x) (ξ : E × ℝ)
    (hξ : ξ.2 - fderiv ℝ ψ x ξ.1 ≠ 0) (u v : E) :
    fderiv ℝ (fun y => (v, fderiv ℝ ψ y v)) x u =
      YAND.graphTangent (fderiv ℝ ψ x)
        (-((fderiv ℝ (fderiv ℝ ψ) x u v) / (ξ.2 - fderiv ℝ ψ x ξ.1)) • ξ.1) +
      ((fderiv ℝ (fderiv ℝ ψ) x u v) / (ξ.2 - fderiv ℝ ψ x ξ.1)) • ξ :=
  YAND.graph_gauss_coordinates hψ hξ u v

theorem actualHessianSymmetric (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) (hψ : ContDiffAt ℝ 2 ψ x) :
    (YAND.coordinateHessian ψ x).IsSymm :=
  YAND.coordinateHessian_symmetric hψ

theorem inverseHessianContraction (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) (hψ : ContDiffAt ℝ 3 ψ x)
    (hA : (YAND.coordinateHessian ψ x).det ≠ 0) (k : ι) :
    fderiv ℝ (fun y => YAND.affineGraphScale (YAND.coordinateHessian ψ y)) x (Pi.single k 1) =
      YAND.affineGraphScale (YAND.coordinateHessian ψ x) / (Fintype.card ι + 2) *
        ∑ i, ∑ j, (YAND.coordinateHessian ψ x)⁻¹ i j * YAND.coordinateThird ψ x j i k :=
  YAND.fderiv_graphScale_hessian_coordinate hψ hA.isUnit k

theorem quadraticHessian (x : Fin 1 → ℝ) :
    YAND.coordinateHessian (fun y : Fin 1 → ℝ => y 0 ^ 2) x = !![2] := by
  let P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd : fderiv ℝ (fun y : Fin 1 → ℝ => y 0 ^ 2) = fun y => (2 * y 0) • P := by
    funext y
    simpa [P] using (P.hasFDerivAt.pow 2).fderiv (x := y)
  have hg : HasFDerivAt (fun y : Fin 1 → ℝ => (2 * y 0) • P)
      (((2 : ℝ) • P).smulRight P) x := by
    simpa [P] using (P.hasFDerivAt.const_mul 2).smul_const P (x := x)
  ext i j
  simp only [YAND.coordinateHessian, hd, hg.fderiv]
  fin_cases i
  fin_cases j
  norm_num [P, ContinuousLinearMap.smulRight_apply]

end GraphGeometryValidation

#print axioms GraphGeometryValidation.actualGraphDerivative
#print axioms GraphGeometryValidation.nonorthogonalDecomposition
#print axioms GraphGeometryValidation.nonorthogonalCoefficient
#print axioms GraphGeometryValidation.actualGauss
#print axioms GraphGeometryValidation.actualHessianSymmetric
#print axioms GraphGeometryValidation.inverseHessianContraction
#print axioms GraphGeometryValidation.quadraticHessian
