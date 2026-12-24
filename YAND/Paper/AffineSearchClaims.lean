import YAND.AffineGeometry.LevelNormalDirection
import YAND.Core.Backtracking

open Module
open scoped InnerProductSpace ContDiff
namespace YAND.Paper
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem 9.8, including actual direction covariance, every acceptance test,
compatible first indices and finite-budget failure. -/
def AffineArmijoClaim : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E),
    0 < B.toLinearEquiv.toLinearMap.det →
    ∀ (f : E → ℝ) (g q : E → E) (x : E),
    ContDiffAt ℝ 3 f (B x) →
    HasGradientFieldOn (f ∘ B) g Set.univ → HasGradientFieldOn f q Set.univ →
    ∀ (hgn : g x ≠ 0) (hqn : q (B x) ≠ 0),
    (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate →
    (gradientTangentHessian f (B x) (q (B x))).Nondegenerate →
    let d := analyticAffineDirection (f ∘ B) x (g x) hdim hgn
    let e := analyticAffineDirection f (B x) (q (B x)) hdim hqn
    ∃ τ : ℝ, 0 < τ ∧ B d = τ • e ∧
      (∀ a : ℝ, B (x + a • d) = B x + (a * τ) • e) ∧
      (∀ a c : ℝ, Armijo (f ∘ B) g x d a c ↔ Armijo f q (B x) e (a * τ) c) ∧
      (∀ initial ratio c m, FirstArmijoIndex (f ∘ B) g x d initial ratio c m ↔
        FirstArmijoIndex f q (B x) e (initial * τ) ratio c m) ∧
      (∀ initial ratio c N,
        (∀ j < N, ¬ Armijo (f ∘ B) g x d (backtrackingStep initial ratio j) c) ↔
        (∀ j < N, ¬ Armijo f q (B x) e (backtrackingStep (initial * τ) ratio j) c)) ∧
      (∀ initial ratio c m n,
        FirstArmijoIndex (f ∘ B) g x d initial ratio c m →
        FirstArmijoIndex f q (B x) e (initial * τ) ratio c n → m = n)

/-- Theorem 9.9 gives corresponding acceptable sets and updates, without claiming
equality of independently initialized numerical selectors. -/
def AffineStrongWolfeClaim : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E),
    0 < B.toLinearEquiv.toLinearMap.det →
    ∀ (f : E → ℝ) (g q : E → E) (x : E),
    ContDiffAt ℝ 3 f (B x) →
    HasGradientFieldOn (f ∘ B) g Set.univ → HasGradientFieldOn f q Set.univ →
    ∀ (hgn : g x ≠ 0) (hqn : q (B x) ≠ 0),
    (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate →
    (gradientTangentHessian f (B x) (q (B x))).Nondegenerate →
    let d := analyticAffineDirection (f ∘ B) x (g x) hdim hgn
    let e := analyticAffineDirection f (B x) (q (B x)) hdim hqn
    ∃ τ : ℝ, 0 < τ ∧ B d = τ • e ∧
      (∀ a : ℝ, B (x + a • d) = B x + (a * τ) • e) ∧
      (∀ a c₁ c₂ : ℝ, StrongWolfe (f ∘ B) g x d a c₁ c₂ ↔
        StrongWolfe f q (B x) e (a * τ) c₁ c₂)

end YAND.Paper
