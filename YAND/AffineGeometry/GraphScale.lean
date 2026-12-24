import YAND.AffineGeometry.DeterminantPower

/-! The positive magnitude in the paper's graph formula.
This module establishes the scalar volume condition, not the full affine normal. -/

open Matrix
open scoped Matrix.Norms.Elementwise

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive Blaschke magnitude in graph coordinates, before the tangential correction. -/
noncomputable def affineGraphScale (A : Matrix ι ι ℝ) : ℝ :=
  |A.det| ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹)

theorem affineGraphScale_pos {A : Matrix ι ι ℝ} (h : IsUnit A.det) :
    0 < affineGraphScale A :=
  Real.rpow_pos_of_pos (abs_pos.mpr h.ne_zero) _

theorem affineGraphScale_pow (A : Matrix ι ι ℝ) :
    affineGraphScale A ^ (Fintype.card ι + 2) = |A.det| :=
  Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)

theorem affineGraphScale_unique {A : Matrix ι ι ℝ} (h : IsUnit A.det) {a : ℝ}
    (ha : 0 < a) (he : a ^ (Fintype.card ι + 2) = |A.det|) :
    a = affineGraphScale A := by
  apply (pow_left_inj₀ ha.le (affineGraphScale_pos h).le (by omega : Fintype.card ι + 2 ≠ 0)).mp
  exact he.trans (affineGraphScale_pow A).symm

/-- The graph volume condition is exactly the positive-root equation, including indefinite forms. -/
theorem graph_volume_iff_power (A : Matrix ι ι ℝ) {a : ℝ} (ha : 0 < a) :
    a = Real.sqrt |(a⁻¹ • A).det| ↔ a ^ (Fintype.card ι + 2) = |A.det| := by
  have hdet : |(a⁻¹ • A).det| = |A.det| / a ^ Fintype.card ι := by
    rw [Matrix.det_smul, abs_mul, abs_pow, abs_inv, abs_of_pos ha]
    simp only [inv_pow, div_eq_mul_inv, mul_comm]
  rw [hdet, eq_comm, Real.sqrt_eq_iff_eq_sq
    (div_nonneg (abs_nonneg _) (pow_nonneg ha.le _)) ha.le,
    div_eq_iff (pow_ne_zero _ ha.ne'), pow_add]
  constructor <;> intro he <;> nlinarith

theorem affineGraphScale_volume {A : Matrix ι ι ℝ} (h : IsUnit A.det) :
    affineGraphScale A = Real.sqrt |((affineGraphScale A)⁻¹ • A).det| :=
  (graph_volume_iff_power A (affineGraphScale_pos h)).2 (affineGraphScale_pow A)

theorem affineGraphScale_unique_of_volume {A : Matrix ι ι ℝ} (h : IsUnit A.det)
    {a : ℝ} (ha : 0 < a) (he : a = Real.sqrt |(a⁻¹ • A).det|) :
    a = affineGraphScale A :=
  affineGraphScale_unique h ha ((graph_volume_iff_power A ha).1 he)

theorem fderiv_affineGraphScale_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix ι ι ℝ} {x : E} (hG : DifferentiableAt ℝ G x)
    (h : IsUnit (G x).det) (v : E) :
    fderiv ℝ (fun z => affineGraphScale (G z)) x v =
      affineGraphScale (G x) / (Fintype.card ι + 2) * trace ((G x)⁻¹ * fderiv ℝ G x v) := by
  have ho : DifferentiableAt ℝ affineGraphScale (G x) :=
    MatrixCalculus.differentiableAt_abs_det_rpow (G x)
      (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) h
  change fderiv ℝ (affineGraphScale ∘ G) x v = _
  rw [fderiv_comp x ho hG, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun A : Matrix ι ι ℝ => |A.det| ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹))
    (G x) (fderiv ℝ G x v) = _
  rw [MatrixCalculus.fderiv_abs_det_rpow_apply _ _ _ h]
  simp only [affineGraphScale, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
  ring

end YAND
