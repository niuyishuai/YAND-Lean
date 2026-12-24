import YAND.AffineGeometry.LevelNormalDirection

open Module
open scoped InnerProductSpace ContDiff
namespace YAND.Paper
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lemma 9.2 for the actual analytic level-set representatives, in the inverse-map convention
of the paper. Nonzero gradients and nondegenerate tangent Hessians express well-definedness. -/
def DirectionCovarianceClaim : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E),
    B.toLinearEquiv.toLinearMap.det = 1 →
    ∀ (f : E → ℝ) (z g q : E),
    ContDiffAt ℝ 3 f (B z) →
    HasFDerivAt (f ∘ B) (innerSL ℝ g) z →
    HasFDerivAt f (innerSL ℝ q) (B z) →
    ∀ (hgn : g ≠ 0) (hqn : q ≠ 0),
    (gradientTangentHessian (f ∘ B) z g).Nondegenerate →
    (gradientTangentHessian f (B z) q).Nondegenerate →
    ∃ c : ℝ, 0 < c ∧
      analyticAffineDirection (f ∘ B) z g hdim hgn =
        c • B.symm (analyticAffineDirection f (B z) q hdim hqn)

/-- Corollary 9.4: positive ambient isotropic scaling preserves the actual descent ray. -/
def IsotropicDirectionClaim : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (ρ : ℝ), 0 < ρ →
    ∀ (f : E → ℝ) (z g q : E),
    ContDiffAt ℝ 3 f (ρ • z) →
    HasFDerivAt (fun x => f (ρ • x)) (innerSL ℝ g) z →
    HasFDerivAt f (innerSL ℝ q) (ρ • z) →
    ∀ (hgn : g ≠ 0) (hqn : q ≠ 0),
    (gradientTangentHessian (fun x => f (ρ • x)) z g).Nondegenerate →
    (gradientTangentHessian f (ρ • z) q).Nondegenerate →
    ∃ c : ℝ, 0 < c ∧
      analyticAffineDirection (fun x => f (ρ • x)) z g hdim hgn =
        c • analyticAffineDirection f (ρ • z) q hdim hqn

end YAND.Paper
