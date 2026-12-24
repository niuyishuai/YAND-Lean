import YAND.AffineGeometry.QuadraticPotential
import YAND.Core.ExactSearch

open Module
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quadraticPotential_gap (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (b : E) (c : ℝ) {z : E} (hz : A z + b = 0) (y : E) :
    quadraticPotential A b c y - quadraticPotential A b c z =
      (1 / 2 : ℝ) * ⟪A (y - z), y - z⟫_ℝ := by
  have hb : b = -A z := eq_neg_of_add_eq_zero_right hz
  have hc : ⟪A y, z⟫_ℝ = ⟪y, A z⟫_ℝ := hA y z
  have h1 : ⟪A y, y⟫_ℝ = ⟪y, A y⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪A z, z⟫_ℝ = ⟪z, A z⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪A z, y⟫_ℝ = ⟪y, A z⟫_ℝ := real_inner_comm _ _
  have h4 : ⟪A y, z⟫_ℝ = ⟪z, A y⟫_ℝ := real_inner_comm _ _
  simp only [quadraticPotential, hb, map_sub, inner_sub_left, inner_sub_right, inner_neg_left]
  linarith only [hc, h1, h2, h3, h4]

theorem quadraticPotential_uniqueMinimum (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (b : E) (c : ℝ)
    {z : E} (hz : A z + b = 0) :
    (∀ y, quadraticPotential A b c z ≤ quadraticPotential A b c y) ∧
      ∀ y, quadraticPotential A b c y = quadraticPotential A b c z ↔ y = z := by
  have hstrict {y : E} (hy : y ≠ z) :
      quadraticPotential A b c z < quadraticPotential A b c y := by
    have hp := hpos (y - z) (sub_ne_zero.mpr hy)
    have he := quadraticPotential_gap A hA b c hz y
    linarith
  constructor
  · intro y
    by_cases hy : y = z
    · simp [hy]
    · exact (hstrict hy).le
  · intro y
    constructor
    · intro he
      by_contra hy
      exact (hstrict hy).ne he.symm
    · rintro rfl
      rfl

variable [FiniteDimensional ℝ E]

theorem quadraticPotential_minimizer (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (b : E) (c : ℝ) :
    let z := -(positiveOperatorEquiv A hpos).symm b
    (∀ y, quadraticPotential A b c z ≤ quadraticPotential A b c y) ∧
      ∀ y, quadraticPotential A b c y = quadraticPotential A b c z ↔ y = z := by
  apply quadraticPotential_uniqueMinimum A hA hpos b c
  change positiveOperatorEquiv A hpos (-(positiveOperatorEquiv A hpos).symm b) + b = 0
  rw [map_neg, (positiveOperatorEquiv A hpos).apply_symm_apply, neg_add_cancel]

theorem quadraticPotential_newton_to_minimizer (A : E →L[ℝ] E)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (b x : E) :
    -(positiveOperatorEquiv A hpos).symm (A x + b) =
      -(positiveOperatorEquiv A hpos).symm b - x := by
  change -(positiveOperatorEquiv A hpos).symm (positiveOperatorEquiv A hpos x + b) = _
  rw [map_add, (positiveOperatorEquiv A hpos).symm_apply_apply]
  abel

omit [FiniteDimensional ℝ E] in
/-- Any exact choice on a ray containing a unique global minimizer reaches that point. -/
theorem exactRayStep_to_uniqueMinimum {f : E → ℝ} {x z d : E} {lam : ℝ}
    (hmin : ∀ y, f z ≤ f y) (huniq : ∀ y, f y = f z → y = z)
    (hlam : 0 < lam) (hd : d = lam • (z - x)) :
    ExactRayStep f x d lam⁻¹ ∧ ∀ α, ExactRayStep f x d α → x + α • d = z := by
  have he : x + lam⁻¹ • d = z := by
    rw [hd, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  constructor
  · refine ⟨(inv_pos.mpr hlam).le, ?_⟩
    intro α hα
    change f (x + lam⁻¹ • d) ≤ f (x + α • d)
    rw [he]
    exact hmin _
  · intro α hα
    apply huniq
    apply le_antisymm
    · have hh := hα.2 (inv_pos.mpr hlam).le
      simpa [he] using hh
    · exact hmin _

end YAND
