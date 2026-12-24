import YAND.Core.LineSearch
import Mathlib.Analysis.Real.Sqrt

/-!
Orientation and fallback in Section 6, and the angle estimate in Lemma 7.3.
The orientation rule takes a candidate as input. The angle estimate uses
the normalization and the bound on its tangential component.
-/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

/-- Orient a supplied candidate, falling back to the unit negative gradient. -/
def orientDirection (g candidate : E) : E :=
  if inner (𝕜 := ℝ) g candidate < 0 then candidate
  else if 0 < inner (𝕜 := ℝ) g candidate then -candidate
  else -(‖g‖⁻¹ • g)

/-- The Section 6 rule is strictly descending at every nonstationary point. -/
theorem orientDirection_strict_descent {g candidate : E} (hg : g ≠ 0) :
    inner (𝕜 := ℝ) g (orientDirection g candidate) < 0 := by
  unfold orientDirection
  split_ifs with hn hp
  · exact hn
  · simpa using neg_neg_of_pos hp
  · rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hg))
      (sq_pos_of_pos (norm_pos_iff.mpr hg)))

/-- Pythagoras for a tangent component and a unit normal. -/
theorem norm_sq_tangent_sub_normal {t n : E} (hn : ‖n‖ = 1)
    (ht : inner (𝕜 := ℝ) t n = 0) : ‖t - n‖ ^ 2 = 1 + ‖t‖ ^ 2 := by
  rw [norm_sub_sq_real, hn, ht]
  ring

/-- Section 7.1's tangent decomposition implies both normalized-run bounds. -/
theorem direction_bounds_of_tangent {g t : E} {T : ℝ} (hg : g ≠ 0)
    (ht : inner (𝕜 := ℝ) t (‖g‖⁻¹ • g) = 0) (hT : ‖t‖ ≤ T) :
    inner (𝕜 := ℝ) g (t - ‖g‖⁻¹ • g) = -‖g‖ ∧
      ‖t - ‖g‖⁻¹ • g‖ ^ 2 ≤ 1 + T ^ 2 := by
  have hn0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hn : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ hn0]
  have ht' : inner (𝕜 := ℝ) t g = 0 := by
    rw [inner_smul_right] at ht
    exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero hn0)
  constructor
  · rw [inner_sub_right, real_inner_comm t g, ht', inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    simp only [zero_sub]
  · rw [norm_sq_tangent_sub_normal hn ht]
    nlinarith [norm_nonneg t]

/-- The positive angle constant appearing in Lemma 7.3. -/
theorem angleConstant_pos (T : ℝ) : 0 < 1 / Real.sqrt (1 + T ^ 2) := by
  positivity

/-- Lemma 7.3's angle bound, with its required normalization made explicit. -/
theorem angle_bound_of_normalization {g d : E} {T : ℝ}
    (hinner : inner (𝕜 := ℝ) g d = -‖g‖)
    (hsize : ‖d‖ ^ 2 ≤ 1 + T ^ 2) :
    (1 / Real.sqrt (1 + T ^ 2)) * ‖g‖ * ‖d‖ ≤ -inner (𝕜 := ℝ) g d := by
  have hs : 0 < Real.sqrt (1 + T ^ 2) := by positivity
  have hd := Real.le_sqrt_of_sq_le hsize
  have hratio : ‖d‖ / Real.sqrt (1 + T ^ 2) ≤ 1 :=
    (div_le_one hs).mpr hd
  have h := mul_le_mul_of_nonneg_right hratio (norm_nonneg g)
  rw [hinner, neg_neg]
  convert h using 1 <;> ring

end
end YAND
