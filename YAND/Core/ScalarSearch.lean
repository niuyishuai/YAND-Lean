import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Logic.Function.Iterate

namespace YAND

/-- Decisions of a scalar-only search. Accepted and failed states are absorbing. -/
inductive ScalarSearchDecision where
  | query (t : ℝ)
  | accept (t : ℝ)
  | failure

/-- A deterministic procedure may store arbitrary scalar history and parameters in S.
Its only oracle inputs are t, F(t), F'(t); function-only procedures ignore the last argument. -/
structure ScalarSearchProcedure (S : Type*) where
  decide : S → ScalarSearchDecision
  observe : S → ℝ → ℝ → ℝ → S

noncomputable def scalarSearchTransition {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) : S :=
  match P.decide s with
  | .query t => P.observe s t (F t) (deriv F t)
  | .accept _ => s
  | .failure => s

noncomputable def scalarSearchTrace {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) (n : ℕ) : S := (scalarSearchTransition P F)^[n] s

/-- Actual oracle query and reply at the specified state, when the decision is a query. -/
noncomputable def scalarSearchObservation {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) : Option (ℝ × ℝ × ℝ) :=
  match P.decide s with
  | .query t => some (t, F t, deriv F t)
  | _ => none

inductive ScalarSearchOutcome where
  | accepted (t : ℝ)
  | failure
  | limit

noncomputable def scalarSearchResult {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) (budget : ℕ) : ScalarSearchOutcome :=
  match P.decide (scalarSearchTrace P F s budget) with
  | .query _ => .limit
  | .accept t => .accepted t
  | .failure => .failure

theorem scalarSearch_same_oracle {S : Type*} (P : ScalarSearchProcedure S)
    {F G : ℝ → ℝ} (he : F = G) (s : S) (n : ℕ) :
    scalarSearchTrace P F s n = scalarSearchTrace P G s n ∧
    P.decide (scalarSearchTrace P F s n) = P.decide (scalarSearchTrace P G s n) ∧
    scalarSearchObservation P F (scalarSearchTrace P F s n) =
      scalarSearchObservation P G (scalarSearchTrace P G s n) ∧
    scalarSearchResult P F s n = scalarSearchResult P G s n := by
  subst G
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem scalarSearchTrace_succ {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) (n : ℕ) :
    scalarSearchTrace P F s (n + 1) = scalarSearchTransition P F (scalarSearchTrace P F s n) :=
  Function.iterate_succ_apply' _ n s

/-- An acceptance remains selected after any extra budget; no further query is performed. -/
theorem scalarSearch_accepted_absorbing {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) {t : ℝ} (ht : P.decide s = .accept t) (n : ℕ) :
    scalarSearchTrace P F s n = s ∧ scalarSearchResult P F s n = .accepted t := by
  have hfix : scalarSearchTransition P F s = s := by simp [scalarSearchTransition, ht]
  have htrace : scalarSearchTrace P F s n = s := Function.iterate_fixed hfix n
  exact ⟨htrace, by simp [scalarSearchResult, htrace, ht]⟩

theorem scalarSearch_failure_absorbing {S : Type*} (P : ScalarSearchProcedure S)
    (F : ℝ → ℝ) (s : S) (ht : P.decide s = .failure) (n : ℕ) :
    scalarSearchTrace P F s n = s ∧ scalarSearchResult P F s n = .failure := by
  have hfix : scalarSearchTransition P F s = s := by simp [scalarSearchTransition, ht]
  have htrace : scalarSearchTrace P F s n = s := Function.iterate_fixed hfix n
  exact ⟨htrace, by simp [scalarSearchResult, htrace, ht]⟩

end YAND
