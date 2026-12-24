import YAND.AffineGeometry.LevelDirectionCovariance

open Module
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal-component convention fixes the positive covariance factor exactly. -/
theorem analyticAffineDirection_covariant_exact
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {z g q : E}
    (hf : ContDiffAt ℝ 3 f (B z))
    (hg : HasFDerivAt (f ∘ B) (innerSL ℝ g) z)
    (hq : HasFDerivAt f (innerSL ℝ q) (B z))
    (hgn : g ≠ 0) (hqn : q ≠ 0)
    (hHg : (gradientTangentHessian (f ∘ B) z g).Nondegenerate)
    (hHq : (gradientTangentHessian f (B z) q).Nondegenerate) :
    B (analyticAffineDirection (f ∘ B) z g hdim hgn) =
      (‖g‖ / ‖q‖) • analyticAffineDirection f (B z) q hdim hqn := by
  obtain ⟨c, _, hc⟩ := analyticAffineDirection_covariant hdim B hf hg hq hgn hqn hHg hHq
  have hgrad (w : E) : ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ :=
    congrArg (fun L : E →L[ℝ] ℝ => L w) (hg.unique (hq.comp z B.hasFDerivAt))
  have hh := hgrad (analyticAffineDirection (f ∘ B) z g hdim hgn)
  rw [hc, inner_smul_right, analyticAffineDirection_inner, analyticAffineDirection_inner] at hh
  have he : c = ‖g‖ / ‖q‖ := (eq_div_iff (norm_ne_zero_iff.mpr hqn)).mpr (by linarith)
  simpa only [he] using hc

/-- Isotropic scaling leaves the oriented affine-normal ray unchanged. -/
theorem analyticAffineDirection_isotropic
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → ℝ} {z g q : E}
    (hf : ContDiffAt ℝ 3 f (ρ • z))
    (hg : HasFDerivAt (fun x => f (ρ • x)) (innerSL ℝ g) z)
    (hq : HasFDerivAt f (innerSL ℝ q) (ρ • z))
    (hgn : g ≠ 0) (hqn : q ≠ 0)
    (hHg : (gradientTangentHessian (fun x => f (ρ • x)) z g).Nondegenerate)
    (hHq : (gradientTangentHessian f (ρ • z) q).Nondegenerate) :
    ∃ c : ℝ, 0 < c ∧
      analyticAffineDirection (fun x => f (ρ • x)) z g hdim hgn =
        c • analyticAffineDirection f (ρ • z) q hdim hqn := by
  let B : E ≃L[ℝ] E := (Units.mk0 ρ hρ.ne') • ContinuousLinearEquiv.refl ℝ E
  obtain ⟨c, hc, he⟩ := analyticAffineDirection_covariant hdim B hf hg hq hgn hqn hHg hHq
  change ρ • analyticAffineDirection (fun x => f (ρ • x)) z g hdim hgn =
    c • analyticAffineDirection f (ρ • z) q hdim hqn at he
  refine ⟨c / ρ, div_pos hc hρ, ?_⟩
  have hh := congrArg (fun v : E => ρ⁻¹ • v) he
  simpa only [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, div_eq_mul_inv, mul_comm] using hh

end YAND
