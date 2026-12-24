import YAND.AffineGeometry.Jacobi

open Matrix
open scoped Matrix.Norms.Elementwise

namespace YAND.MatrixCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiff_adjugate (n : ℕ) :
    ContDiff ℝ n (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply (contDiff_det (𝕜 := ℝ) (n := n)).comp
  apply contDiff_pi.2
  intro k
  apply contDiff_pi.2
  intro l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    convert (contDiff_const (𝕜 := ℝ) (n := n) (E := ι → ι → ℝ)
      (c := (Pi.single i 1 : ι → ℝ) l)) using 1 <;> rfl
  · simp only [Matrix.updateRow_ne hk]
    convert (contDiff_apply_apply ℝ ℝ k l (n := n)) using 1 <;> rfl

theorem contDiffAt_matrix_inv (n : ℕ) (A : Matrix ι ι ℝ) (h : IsUnit A.det) :
    ContDiffAt ℝ n (fun M : Matrix ι ι ℝ => M⁻¹) A := by
  have hd : ContDiffAt ℝ n (Matrix.det : Matrix ι ι ℝ → ℝ) A :=
    (contDiff_det (𝕜 := ℝ) (n := n)).contDiffAt
  convert (hd.inv h.ne_zero).smul (contDiff_adjugate n).contDiffAt using 1
  ext M i j
  simp [Matrix.inv_def, Ring.inverse_eq_inv]

end YAND.MatrixCalculus
