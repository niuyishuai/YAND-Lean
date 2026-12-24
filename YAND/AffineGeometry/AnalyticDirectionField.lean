import YAND.AffineGeometry.DirectionCovarianceScale
import YAND.Core.AffineSearch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open Module
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual analytic direction, with a zero value used only by exact stationary stopping. -/
noncomputable def analyticDirectionField (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) : E := by
  classical
  exact if h : g x = 0 then 0 else analyticAffineDirection f x (g x) hdim h

theorem analyticDirectionField_of_ne (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : g x ≠ 0) :
    analyticDirectionField f g hdim x = analyticAffineDirection f x (g x) hdim hg := by
  simp only [analyticDirectionField, dite_eq_right hg]

theorem analyticDirectionField_of_eq (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : g x = 0) :
    analyticDirectionField f g hdim x = 0 := by simp only [analyticDirectionField, dite_eq_left hg]

/-- Negative-slope normalization. At a stationary point the analytic field is zero and stops. -/
noncomputable def normalizedAffineField (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) : E :=
  ‖g x‖⁻¹ • analyticDirectionField f g hdim x

theorem normalizedAffineField_slope (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : g x ≠ 0) :
    ⟪g x, normalizedAffineField f g hdim x⟫_ℝ = -1 := by
  rw [normalizedAffineField, inner_smul_right, analyticDirectionField_of_ne f g hdim x hg,
    analyticAffineDirection_inner]
  field_simp [norm_ne_zero_iff.mpr hg]

theorem normalizedAffineField_eq_slope (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : g x ≠ 0) :
    normalizedAffineField f g hdim x =
      (-⟪g x, analyticDirectionField f g hdim x⟫_ℝ)⁻¹ • analyticDirectionField f g hdim x := by
  rw [analyticDirectionField_of_ne _ _ _ _ hg, analyticAffineDirection_inner, neg_neg]
  rw [normalizedAffineField, analyticDirectionField_of_ne _ _ _ _ hg]

omit [FiniteDimensional ℝ E] in
theorem slopeNormalization_smul (g d : E) {a : ℝ} (ha : a ≠ 0) :
    (-⟪g, a • d⟫_ℝ)⁻¹ • (a • d) = (-⟪g, d⟫_ℝ)⁻¹ • d := by
  rw [inner_smul_right, ← mul_neg, _root_.mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ha, mul_one]

theorem hasDerivAt_normalizedAffineRay (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : g x ≠ 0)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasDerivAt (fun t : ℝ => f (x + t • normalizedAffineField f g hdim x)) (-1) 0 := by
  have hp : HasDerivAt (fun t : ℝ => x + t • normalizedAffineField f g hdim x)
      (normalizedAffineField f g hdim x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (normalizedAffineField f g hdim x)).const_add x
  have hf' : HasFDerivAt f (innerSL ℝ (g x))
      (x + (0 : ℝ) • normalizedAffineField f g hdim x) := by simpa using hf
  simpa only [Function.comp_def, innerSL_apply_apply, normalizedAffineField_slope f g hdim x hg]
    using hf'.comp_hasDerivAt 0 hp

theorem normalizedAffineField_covariant (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E} {x : E}
    (hf : ContDiffAt ℝ 3 f (B x))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ)
    (hHg : g x ≠ 0 → (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate)
    (hHq : q (B x) ≠ 0 → (gradientTangentHessian f (B x) (q (B x))).Nondegenerate) :
    B (normalizedAffineField (f ∘ B) g hdim x) = normalizedAffineField f q hdim (B x) := by
  by_cases hgn : g x = 0
  · have hqn := (gradient_comp_zero_iff B hg hq x).mp hgn
    simp [normalizedAffineField, analyticDirectionField_of_eq _ _ _ _ hgn,
      analyticDirectionField_of_eq _ _ _ _ hqn]
  · have hqn : q (B x) ≠ 0 := mt (gradient_comp_zero_iff B hg hq x).mpr hgn
    rw [normalizedAffineField, normalizedAffineField, map_smul,
      analyticDirectionField_of_ne _ _ _ _ hgn, analyticDirectionField_of_ne _ _ _ _ hqn,
      analyticAffineDirection_covariant_exact hdim B hf (hg x (Set.mem_univ _))
        (hq (B x) (Set.mem_univ _)) hgn hqn (hHg hgn) (hHq hqn), smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hgn]

/-- The identical scalar functions queried by the two implementations. -/
theorem normalizedAffine_ray_eq (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E} {x : E}
    (hf : ContDiffAt ℝ 3 f (B x))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : HasGradientFieldOn f q Set.univ)
    (hHg : g x ≠ 0 → (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate)
    (hHq : q (B x) ≠ 0 → (gradientTangentHessian f (B x) (q (B x))).Nondegenerate) :
    (fun t : ℝ => (f ∘ B) (x + t • normalizedAffineField (f ∘ B) g hdim x)) =
      (fun t : ℝ => f (B x + t • normalizedAffineField f q hdim (B x))) := by
  funext t
  simp only [Function.comp_apply, map_add, map_smul,
    normalizedAffineField_covariant hdim B hf hg hq hHg hHq]

end YAND
