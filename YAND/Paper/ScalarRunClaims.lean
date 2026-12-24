import YAND.Convergence.AffineExactRuns
import YAND.Convergence.ScalarCovariance
open Module
open scoped ContDiff
namespace YAND.Paper
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem 9.6: mapped admissible exact runs, with separate unique/coupled selection conclusions. -/
def AffineExactRunClaim : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E),
    0 < B.toLinearEquiv.toLinearMap.det →
    ∀ (f : E → ℝ) (g q : E → E) (x : ℕ → E) (a : ℕ → ℝ),
    HasGradientFieldOn (f ∘ B) g Set.univ → HasGradientFieldOn f q Set.univ →
    (∀ k, ContDiffAt ℝ 3 f (B (x k))) →
    (∀ k, g (x k) ≠ 0 → (gradientTangentHessian (f ∘ B) (x k) (g (x k))).Nondegenerate) →
    (∀ k, q (B (x k)) ≠ 0 → (gradientTangentHessian f (B (x k)) (q (B (x k)))).Nondegenerate) →
    AnalyticExactRun (f ∘ B) g hdim x a →
    AnalyticExactRun f q hdim (B ∘ x) (fun k => a k * (‖g (x k)‖ / ‖q (B (x k))‖)) ∧
    ∀ (y : ℕ → E) (b : ℕ → ℝ), AnalyticExactRun f q hdim y b → y 0 = B (x 0) →
      ((∀ k u v, ExactLineSearchStep f (B (x k)) (analyticDirectionField f q hdim (B (x k))) u →
        ExactLineSearchStep f (B (x k)) (analyticDirectionField f q hdim (B (x k))) v → u = v) →
        ∀ k, y k = B (x k)) ∧
      ((∀ k, y k = B (x k) → g (x k) ≠ 0 → b k = a k * (‖g (x k)‖ / ‖q (B (x k))‖)) →
        ∀ k, y k = B (x k))

/-- Theorem 9.11: actual deterministic scalar queries, carried states, outcomes and iterates.
All finite prefixes are compared, including the prefixes of an unlimited search. -/
def ScalarProcedureCovarianceClaim (S : Type*) : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (B : E ≃L[ℝ] E),
    0 < B.toLinearEquiv.toLinearMap.det →
    ∀ (f : E → ℝ) (g q : E → E) (P : ScalarSearchProcedure S)
      (budget : ℕ → ℕ) (s₀ : ScalarYANDState E S),
    HasGradientFieldOn (f ∘ B) g Set.univ → HasGradientFieldOn f q Set.univ →
    (∀ k, ContDiffAt ℝ 3 f (B (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).point)) →
    (∀ k, let x := (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).point
      g x ≠ 0 → (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate) →
    (∀ k, let x := (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).point
      q (B x) ≠ 0 → (gradientTangentHessian f (B x) (q (B x))).Nondegenerate) →
    ∀ k,
      let sx := scalarYANDRun (f ∘ B) g hdim P budget s₀ k
      let sy := scalarYANDRun f q hdim P budget (s₀.map B) k
      let F := fun t : ℝ => (f ∘ B) (sx.point + t • normalizedAffineField (f ∘ B) g hdim sx.point)
      let G := fun t : ℝ => f (sy.point + t • normalizedAffineField f q hdim sy.point)
      sx.map B = sy ∧ (g sx.point = 0 ↔ q sy.point = 0) ∧
      (g sx.point ≠ 0 → HasDerivAt F (-1) 0) ∧
      ∀ n,
        scalarSearchTrace P F sx.scalarState n = scalarSearchTrace P G sy.scalarState n ∧
        P.decide (scalarSearchTrace P F sx.scalarState n) =
          P.decide (scalarSearchTrace P G sy.scalarState n) ∧
        scalarSearchObservation P F (scalarSearchTrace P F sx.scalarState n) =
          scalarSearchObservation P G (scalarSearchTrace P G sy.scalarState n) ∧
        scalarSearchResult P F sx.scalarState n = scalarSearchResult P G sy.scalarState n

end YAND.Paper
