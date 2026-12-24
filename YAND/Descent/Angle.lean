import YAND.Descent.Orientation
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def descentCosine (g d : E) : ℝ :=
  Real.cos (InnerProductGeometry.angle (-g) d)

theorem descentCosine_eq (g d : E) :
    descentCosine g d = -inner (𝕜 := ℝ) g d / (‖g‖ * ‖d‖) := by
  simp [descentCosine, InnerProductGeometry.cos_angle]

theorem descentCosine_lower {g d : E} {T : ℝ} (hg : g ≠ 0)
    (hn : inner (𝕜 := ℝ) g d = -‖g‖) (hs : ‖d‖ ^ 2 ≤ 1 + T ^ 2) :
    1 / Real.sqrt (1 + T ^ 2) ≤ descentCosine g d := by
  have hd : d ≠ 0 := by intro h; simp [h] at hn; exact hg hn
  rw [descentCosine_eq]
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hd))).mpr
  simpa only [mul_assoc] using angle_bound_of_normalization hn hs

theorem descentCosine_sq_mul_norm_sq {g d : E} (hg : g ≠ 0) :
    (descentCosine g d) ^ 2 * ‖g‖ ^ 2 = (inner (𝕜 := ℝ) g d) ^ 2 / ‖d‖ ^ 2 := by
  rw [descentCosine_eq]
  have hgn := norm_ne_zero_iff.mpr hg
  by_cases hd : d = 0
  · simp [hd]
  · have hdn := norm_ne_zero_iff.mpr hd
    field_simp

end YAND
