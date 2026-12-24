import YAND.AffineGeometry.GraphScale

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive scale for a non-unit initial frame volume. -/
noncomputable def affineTransversalScale (A : Matrix ι ι ℝ) (θ : ℝ) : ℝ :=
  (|A.det| / θ ^ 2) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹)

theorem affineTransversalScale_pos {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {θ : ℝ} (hθ : 0 < θ) : 0 < affineTransversalScale A θ :=
  Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hA.ne_zero) (pow_pos hθ 2)) _

theorem affineTransversalScale_pow (A : Matrix ι ι ℝ) (θ : ℝ) :
    affineTransversalScale A θ ^ (Fintype.card ι + 2) = |A.det| / θ ^ 2 :=
  Real.rpow_inv_natCast_pow (div_nonneg (abs_nonneg _) (sq_nonneg _)) (by omega)

theorem transversal_volume_iff_power (A : Matrix ι ι ℝ) {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) :
    a * θ = Real.sqrt |(a⁻¹ • A).det| ↔
      a ^ (Fintype.card ι + 2) * θ ^ 2 = |A.det| := by
  have hdet : |(a⁻¹ • A).det| = |A.det| / a ^ Fintype.card ι := by
    rw [Matrix.det_smul, abs_mul, abs_pow, abs_inv, abs_of_pos ha]
    simp only [inv_pow, div_eq_mul_inv, mul_comm]
  rw [hdet, eq_comm, Real.sqrt_eq_iff_eq_sq
    (div_nonneg (abs_nonneg _) (pow_nonneg ha.le _)) (mul_nonneg ha.le hθ.le),
    div_eq_iff (pow_ne_zero _ ha.ne')]
  have he : (a * θ) ^ 2 * a ^ Fintype.card ι = a ^ (Fintype.card ι + 2) * θ ^ 2 := by
    rw [pow_add]
    ring
  rw [he, eq_comm]

theorem affineTransversalScale_volume {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {θ : ℝ} (hθ : 0 < θ) :
    affineTransversalScale A θ * θ =
      Real.sqrt |((affineTransversalScale A θ)⁻¹ • A).det| := by
  apply (transversal_volume_iff_power A (affineTransversalScale_pos hA hθ) hθ).2
  rw [affineTransversalScale_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hθ.ne')]

theorem affineTransversalScale_unique_of_volume {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hv : a * θ = Real.sqrt |(a⁻¹ • A).det|) : a = affineTransversalScale A θ := by
  apply (pow_left_inj₀ ha.le (affineTransversalScale_pos hA hθ).le
    (by omega : Fintype.card ι + 2 ≠ 0)).mp
  rw [affineTransversalScale_pow]
  exact (eq_div_iff (pow_ne_zero 2 hθ.ne')).2 ((transversal_volume_iff_power A ha hθ).1 hv)

@[simp] theorem affineTransversalScale_one (A : Matrix ι ι ℝ) :
    affineTransversalScale A 1 = affineGraphScale A := by
  simp [affineTransversalScale, affineGraphScale]

end YAND
