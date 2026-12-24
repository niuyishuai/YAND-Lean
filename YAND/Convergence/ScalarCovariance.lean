import YAND.AffineGeometry.AnalyticDirectionField
import YAND.Core.ScalarSearch
open Module
open scoped ContDiff
namespace YAND

/-- Point, carried scalar search state, and a persistent halt flag. -/
structure ScalarYANDState (E S : Type*) where
  point : E
  scalarState : S
  halted : Bool

def ScalarYANDState.map {E F S : Type*} (B : E → F) (s : ScalarYANDState E S) :
    ScalarYANDState F S := ⟨B s.point, s.scalarState, s.halted⟩

variable {ι E S : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One actual scalar-search YAND step. Failed/limited searches and exact stationary points halt;
terminal states are extended constantly. Scalar history is carried into the next search. -/
noncomputable def scalarYANDStep (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (P : ScalarSearchProcedure S) (budget : ℕ) (s : ScalarYANDState E S) : ScalarYANDState E S := by
  classical
  exact if s.halted then s else if g s.point = 0 then {s with halted := true} else
    let F := fun t : ℝ => f (s.point + t • normalizedAffineField f g hdim s.point)
    let s' := scalarSearchTrace P F s.scalarState budget
    match scalarSearchResult P F s.scalarState budget with
    | .accepted t => ⟨s.point + t • normalizedAffineField f g hdim s.point, s', false⟩
    | .failure => ⟨s.point, s', true⟩
    | .limit => ⟨s.point, s', true⟩

theorem scalarYANDStep_covariant (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (P : ScalarSearchProcedure S) (budget : ℕ) (s : ScalarYANDState E S)
    (hf : ContDiffAt ℝ 3 f (B s.point))
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ) (hq : HasGradientFieldOn f q Set.univ)
    (hHg : g s.point ≠ 0 → (gradientTangentHessian (f ∘ B) s.point (g s.point)).Nondegenerate)
    (hHq : q (B s.point) ≠ 0 → (gradientTangentHessian f (B s.point) (q (B s.point))).Nondegenerate) :
    (scalarYANDStep (f ∘ B) g hdim P budget s).map B =
      scalarYANDStep f q hdim P budget (s.map B) := by
  classical
  have hz := gradient_comp_zero_iff B hg hq s.point
  have hv := normalizedAffineField_covariant hdim B hf hg hq hHg hHq
  have hF := normalizedAffine_ray_eq hdim B hf hg hq hHg hHq
  cases hh : s.halted with
  | true => simp [scalarYANDStep, ScalarYANDState.map, hh]
  | false =>
    by_cases hs : g s.point = 0
    · have hqs := hz.mp hs
      simp [scalarYANDStep, ScalarYANDState.map, hh, hs, hqs]
    · have hqs : q (B s.point) ≠ 0 := mt hz.mpr hs
      simp only [scalarYANDStep, ScalarYANDState.map, hh, Bool.false_eq_true, ↓reduceIte,
        hs, hqs, hF]
      cases scalarSearchResult P
        (fun t : ℝ => f (B s.point + t • normalizedAffineField f q hdim (B s.point)))
        s.scalarState budget <;>
        simp [map_add, map_smul, hv]

/-- The concrete outer iteration, with a common budget schedule and carried scalar state. -/
noncomputable def scalarYANDRun (f : E → ℝ) (g : E → E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (P : ScalarSearchProcedure S)
    (budget : ℕ → ℕ) (s₀ : ScalarYANDState E S) : ℕ → ScalarYANDState E S
  | 0 => s₀
  | k + 1 => scalarYANDStep f g hdim P (budget k) (scalarYANDRun f g hdim P budget s₀ k)

theorem scalarYANDRun_covariant (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {g q : E → E}
    (P : ScalarSearchProcedure S) (budget : ℕ → ℕ) (s₀ : ScalarYANDState E S)
    (hg : HasGradientFieldOn (f ∘ B) g Set.univ) (hq : HasGradientFieldOn f q Set.univ)
    (hf : ∀ k, ContDiffAt ℝ 3 f (B (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).point))
    (hHg : ∀ k, let x := (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).point
      g x ≠ 0 → (gradientTangentHessian (f ∘ B) x (g x)).Nondegenerate)
    (hHq : ∀ k, let x := (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).point
      q (B x) ≠ 0 → (gradientTangentHessian f (B x) (q (B x))).Nondegenerate) :
    ∀ k, (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).map B =
      scalarYANDRun f q hdim P budget (s₀.map B) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scalarYANDRun, scalarYANDRun, ← ih]
    exact scalarYANDStep_covariant hdim B P (budget k) _ (hf k) hg hq (hHg k) (hHq k)

end YAND
