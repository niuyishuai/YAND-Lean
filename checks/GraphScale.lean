import YAND

open Matrix
open scoped Matrix Matrix.Norms.Elementwise
namespace GraphScaleValidation

theorem positiveVolumeUnique (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : A.det ≠ 0) :
    ∃! a : ℝ, 0 < a ∧ a = Real.sqrt |(a⁻¹ • A).det| := by
  refine ⟨YAND.affineGraphScale A,
    ⟨YAND.affineGraphScale_pos h.isUnit, YAND.affineGraphScale_volume h.isUnit⟩, ?_⟩
  intro a ha
  exact YAND.affineGraphScale_unique_of_volume h.isUnit ha.1 ha.2

theorem volumeEquation (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a : ℝ) (ha : 0 < a) :
    a = Real.sqrt |(a⁻¹ • A).det| ↔ a ^ (Fintype.card ι + 2) = |A.det| :=
  YAND.graph_volume_iff_power A ha

theorem actualMatrixField (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → Matrix ι ι ℝ) (x v : E)
    (hG : DifferentiableAt ℝ G x) (h : (G x).det ≠ 0) :
    fderiv ℝ (fun z => YAND.affineGraphScale (G z)) x v =
      YAND.affineGraphScale (G x) / (Fintype.card ι + 2) *
        Matrix.trace ((G x)⁻¹ * fderiv ℝ G x v) :=
  YAND.fderiv_affineGraphScale_comp_apply hG h.isUnit v

theorem indefiniteScale :
    YAND.affineGraphScale (!![16, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  symm
  apply YAND.affineGraphScale_unique (by norm_num [Matrix.det_fin_two]) (by norm_num)
  norm_num [Matrix.det_fin_two]

theorem indefiniteScaleDerivative :
    fderiv ℝ (fun C : Matrix (Fin 2) (Fin 2) ℝ => YAND.affineGraphScale C)
      !![1, 0; 0, -1] !![0, 0; 0, -1] = (1 / 4 : ℝ) := by
  change fderiv ℝ (fun C : Matrix (Fin 2) (Fin 2) ℝ =>
    |C.det| ^ (((Fintype.card (Fin 2) + 2 : ℕ) : ℝ)⁻¹)) _ _ = _
  rw [YAND.MatrixCalculus.fderiv_abs_det_rpow_apply _ _ _
    (by norm_num [Matrix.det_fin_two])]
  norm_num [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem emptyIndexScale (A : Matrix (Fin 0) (Fin 0) ℝ) :
    YAND.affineGraphScale A = 1 := by
  simp [YAND.affineGraphScale]

end GraphScaleValidation

#print axioms GraphScaleValidation.positiveVolumeUnique
#print axioms GraphScaleValidation.volumeEquation
#print axioms GraphScaleValidation.actualMatrixField
#print axioms GraphScaleValidation.indefiniteScale
#print axioms GraphScaleValidation.indefiniteScaleDerivative
#print axioms GraphScaleValidation.emptyIndexScale
