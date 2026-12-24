import YAND.AffineGeometry.GraphScale
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Matrix
open scoped Matrix.Norms.Elementwise

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate Hessian obtained from two genuine Fréchet derivatives. -/
noncomputable def coordinateHessian (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ ψ) x (Pi.single i 1) (Pi.single j 1)

theorem coordinateHessian_contDiffAt {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) : ContDiffAt ℝ 1 (coordinateHessian ψ) x := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) x := h1.fderiv_right (by norm_num)
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  exact (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem coordinateHessian_symmetric {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) : (coordinateHessian ψ x).IsSymm := by
  ext i j
  exact (hψ.isSymmSndFDerivAt (by simp)).eq _ _

/-- A third coordinate derivative is the derivative of the actual Hessian entry. -/
noncomputable def coordinateThird (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) (i j k : ι) : ℝ :=
  fderiv ℝ (fun y => coordinateHessian ψ y i j) x (Pi.single k 1)

theorem coordinateHessian_fderiv_entry {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (i j k : ι) :
    fderiv ℝ (coordinateHessian ψ) x (Pi.single k 1) i j = coordinateThird ψ x i j k := by
  have hd := (coordinateHessian_contDiffAt hψ).differentiableAt (by simp)
  unfold coordinateThird
  rw [fderiv_apply (differentiableAt_pi.mp hd i) j, fderiv_apply hd i]
  rfl

/-- The paper's inverse-Hessian/third-derivative contraction. -/
theorem fderiv_graphScale_hessian_coordinate {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (hA : IsUnit (coordinateHessian ψ x).det) (k : ι) :
    fderiv ℝ (fun y => affineGraphScale (coordinateHessian ψ y)) x (Pi.single k 1) =
      affineGraphScale (coordinateHessian ψ x) / (Fintype.card ι + 2) *
        ∑ i, ∑ j, (coordinateHessian ψ x)⁻¹ i j * coordinateThird ψ x j i k := by
  rw [fderiv_affineGraphScale_comp_apply
    ((coordinateHessian_contDiffAt hψ).differentiableAt (by simp)) hA]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [coordinateHessian_fderiv_entry hψ]

end YAND
