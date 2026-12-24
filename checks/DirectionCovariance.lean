import YAND
open Module
open scoped InnerProductSpace ContDiff
namespace DirectionCovarianceValidation
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem lemma91 : YAND.Paper.DirectionCovarianceClaim ι E :=
  YAND.Paper.direction_covariance ι E

theorem corollary93 : YAND.Paper.IsotropicDirectionClaim ι E :=
  YAND.Paper.isotropic_direction ι E

/-- Includes orientation-reversing B; no determinant-one assumption is smuggled into the bridge. -/
theorem actualFactor (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) (f : E → ℝ) (z g q : E)
    (hf : ContDiffAt ℝ 3 f (B z))
    (hg : HasFDerivAt (f ∘ B) (innerSL ℝ g) z)
    (hq : HasFDerivAt f (innerSL ℝ q) (B z))
    (hgn : g ≠ 0) (hqn : q ≠ 0)
    (hHg : (YAND.gradientTangentHessian (f ∘ B) z g).Nondegenerate)
    (hHq : (YAND.gradientTangentHessian f (B z) q).Nondegenerate) :
    B (YAND.analyticAffineDirection (f ∘ B) z g hdim hgn) =
      (‖g‖ / ‖q‖) • YAND.analyticAffineDirection f (B z) q hdim hqn :=
  YAND.analyticAffineDirection_covariant_exact hdim B hf hg hq hgn hqn hHg hHq

end DirectionCovarianceValidation
#print axioms DirectionCovarianceValidation.lemma91
#print axioms DirectionCovarianceValidation.corollary93
#print axioms DirectionCovarianceValidation.actualFactor
