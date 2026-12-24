import YAND
import Mathlib.Analysis.Calculus.FDeriv.Pow

open Filter
open scoped Topology ContDiff
namespace ImplicitGeometryValidation

theorem actualCubicRegularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} {z : E × ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f z) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ E ℝ) :
    ∃ ψ : E → ℝ, ψ z.1 = z.2 ∧ ContDiffAt ℝ 3 ψ z.1 ∧ fderiv ℝ ψ z.1 = 0 ∧
      (∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) ∧
      ∀ᶠ y in 𝓝 z, f y = f z ↔ ψ y.1 = y.2 :=
  YAND.exists_normalAligned_implicitGraph hf (by norm_num) hq hD

private def P : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private def Q : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
private def mixedPolynomial (p : ℝ × ℝ) : ℝ := p.2 + p.1 ^ 2 + p.1 * p.2
private noncomputable def mixedHessian : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  ((2 : ℝ) • P + Q).smulRight P + P.smulRight Q

private theorem mixed_first (p : ℝ × ℝ) :
    fderiv ℝ mixedPolynomial p = (2 * p.1 + p.2) • P + (1 + p.1) • Q := by
  have hd := (Q.hasFDerivAt.add (P.hasFDerivAt.pow 2)).add (P.hasFDerivAt.mul Q.hasFDerivAt) (x := p)
  change HasFDerivAt mixedPolynomial _ p at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [P, Q]
  ring

private theorem mixed_second_map (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ mixedPolynomial) p = mixedHessian := by
  have hfirst : fderiv ℝ mixedPolynomial = fun y => (2 * y.1 + y.2) • P + (1 + y.1) • Q :=
    funext mixed_first
  have hd := (((P.hasFDerivAt.const_mul 2).add Q.hasFDerivAt).smul_const P).add
    ((P.hasFDerivAt.const_add 1).smul_const Q) (x := p)
  rw [hfirst]
  exact hd.fderiv

private theorem mixed_second (p u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ mixedPolynomial) p u v =
      (2 * u.1 + u.2) * v.1 + u.1 * v.2 := by
  rw [mixed_second_map]
  simp [mixedHessian, P, Q, ContinuousLinearMap.smulRight_apply]

private theorem mixed_third (p w u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ mixedPolynomial)) p w u v = 0 := by
  rw [show fderiv ℝ (fderiv ℝ mixedPolynomial) = fun _ => mixedHessian from funext mixed_second_map]
  simp

/-- The mixed Hessian creates a nonzero cubic graph term even when the objective has no cubic term. -/
theorem mixedNormalTermIsNecessary :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ 3 ψ 0 ∧
      (∀ᶠ y in 𝓝 ((0, 0) : ℝ × ℝ), mixedPolynomial y = 0 ↔ ψ y.1 = y.2) ∧
      fderiv ℝ (fderiv ℝ ψ) 0 1 1 = -2 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 1 1 1 = 6 := by
  have hf : ContDiffAt ℝ 3 mixedPolynomial (0, 0) := by unfold mixedPolynomial; fun_prop
  have hD : fderiv ℝ mixedPolynomial (0, 0) = (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp [mixed_first, Q]
  obtain ⟨ψ, hz, hp, hd, he, hi⟩ := YAND.exists_normalAligned_implicitGraph hf (by norm_num) (by norm_num : (1 : ℝ) ≠ 0) hD
  have h2 := YAND.normalAligned_implicitGraph_secondFDeriv (hf.of_le (by norm_num))
    (hp.of_le (by norm_num)) hz (by norm_num : (1 : ℝ) ≠ 0) hD hd he 1 1
  have h3 := YAND.normalAligned_implicitGraph_thirdFDeriv hf hp hz (by norm_num : (1 : ℝ) ≠ 0) hD hd he 1 1 1
  refine ⟨ψ, hz, hp, ?_, ?_, ?_⟩
  · simpa only [mixedPolynomial, zero_add, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hi
  · norm_num [mixed_second] at h2
    exact h2
  · norm_num [mixed_second, mixed_third] at h3
    exact h3

theorem generalThirdChainRule
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {φ : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f (φ x)) (hφ : ContDiffAt ℝ 3 φ x) (w u v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ φ))) x w u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (φ x)
        (fderiv ℝ φ x w) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ (fderiv ℝ φ) x w u) (fderiv ℝ φ x v) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x u) (fderiv ℝ (fderiv ℝ φ) x w v) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x w) (fderiv ℝ (fderiv ℝ φ) x u v) +
      fderiv ℝ f (φ x) (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x w u v) :=
  YAND.thirdFDeriv_fun_comp hf hφ w u v

end ImplicitGeometryValidation

#print axioms ImplicitGeometryValidation.actualCubicRegularity
#print axioms ImplicitGeometryValidation.mixedNormalTermIsNecessary
#print axioms ImplicitGeometryValidation.generalThirdChainRule
