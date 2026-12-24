import YAND.AffineGeometry.QuadraticNormal
import YAND.AffineGeometry.QuadraticMatrix
import YAND.Convergence.QuadraticExact
open Module
open scoped InnerProductSpace ContDiff
namespace YAND.Paper

/-- Theorem 3.1. The affine-normal direction is a positive multiple of the Newton direction. -/
def QuadraticAffineNormalClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (A : E →L[ℝ] E), A.toLinearMap.IsSymmetric →
    ∀ (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (b : E) (c : ℝ) (x : E)
      (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : A x + b ≠ 0),
    HasFDerivAt (quadraticPotential A b c) (innerSL ℝ (A x + b)) x ∧
    (∀ u v, fderiv ℝ (fderiv ℝ (quadraticPotential A b c)) x u v = ⟪A u, v⟫_ℝ) ∧
    (gradientTangentHessian (quadraticPotential A b c) x (A x + b)).Nondegenerate ∧
    ∃ lam : ℝ, 0 < lam ∧
      analyticAffineDirection (quadraticPotential A b c) x (A x + b) hdim hg =
        lam • (-(positiveOperatorEquiv A hpos).symm (A x + b))

/-- Corollary 3.2. Exact steps exist and every such step reaches the unique minimizer. -/
def QuadraticExactStepClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (A : E →L[ℝ] E), A.toLinearMap.IsSymmetric →
    ∀ (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (b : E) (c : ℝ) (x : E)
      (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : A x + b ≠ 0),
    let f := quadraticPotential A b c
    let z := -(positiveOperatorEquiv A hpos).symm b
    let d := analyticAffineDirection f x (A x + b) hdim hg
    (∀ y, f z ≤ f y) ∧ (∀ y, f y = f z ↔ y = z) ∧
    ∃ α : ℝ, 0 < α ∧ ExactRayStep f x d α ∧ x + α • d = z ∧
      ∀ β : ℝ, ExactRayStep f x d β → x + β • d = z

end YAND.Paper
