import YAND
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases

open Matrix
open scoped Matrix.Norms.Elementwise
namespace GraphNormalValidation

theorem positiveVolumeAndCorrection (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) (hψ : ContDiffAt ℝ 3 ψ x)
    (hA : (YAND.coordinateHessian ψ x).det ≠ 0) :
    DifferentiableAt ℝ (YAND.coordinateHessian ψ) x ∧
    ∃! ξ : (ι → ℝ) × ℝ,
      0 < YAND.graphConormal (fderiv ℝ ψ x) ξ ∧
      YAND.graphConormal (fderiv ℝ ψ x) ξ =
        Real.sqrt |((YAND.graphConormal (fderiv ℝ ψ x) ξ)⁻¹ • YAND.coordinateHessian ψ x).det| ∧
      ∀ u, fderiv ℝ (fun y => YAND.affineGraphScale (YAND.coordinateHessian ψ y)) x u +
        fderiv ℝ (fderiv ℝ ψ) x u ξ.1 = 0 :=
  YAND.graphAffineNormal_existsUnique hψ hA.isUnit

theorem trueBilinearHessian (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (x u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ ψ) x u v = u ⬝ᵥ (YAND.coordinateHessian ψ x) *ᵥ v :=
  YAND.coordinateHessian_bilinear_apply ψ x u v

theorem trueCorrection (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → ℝ) (x u : ι → ℝ)
    (hA : (YAND.coordinateHessian ψ x).det ≠ 0) :
    fderiv ℝ (fun y => YAND.affineGraphScale (YAND.coordinateHessian ψ y)) x u +
      fderiv ℝ (fderiv ℝ ψ) x u (YAND.graphAffineNormal ψ x).1 = 0 :=
  YAND.graphAffineNormal_correction hA.isUnit u

private theorem quadraticHessian (x : Fin 1 → ℝ) :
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

theorem parabolaNormal (x : Fin 1 → ℝ) :
    YAND.graphAffineNormal (fun y : Fin 1 → ℝ => y 0 ^ 2) x =
      (0, (2 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hH : YAND.coordinateHessian (fun y : Fin 1 → ℝ => y 0 ^ 2) = fun _ => !![2] :=
    funext quadraticHessian
  have hd : YAND.graphScaleDifferential (fun y : Fin 1 → ℝ => y 0 ^ 2) x = 0 := by
    ext i
    change fderiv ℝ (fun y => YAND.affineGraphScale
      (YAND.coordinateHessian (fun z : Fin 1 → ℝ => z 0 ^ 2) y)) x (Pi.single i 1) = 0
    rw [hH]
    simp
  norm_num [YAND.graphAffineNormal, hd, hH,
    YAND.affineGraphScale, Matrix.det_fin_one]

end GraphNormalValidation

#print axioms GraphNormalValidation.positiveVolumeAndCorrection
#print axioms GraphNormalValidation.trueBilinearHessian
#print axioms GraphNormalValidation.trueCorrection
#print axioms GraphNormalValidation.parabolaNormal
