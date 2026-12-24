import YAND
import YAND.AffineGeometry.QuadraticPotential
import Mathlib.Analysis.Asymptotics.Lemmas

open Module Asymptotics
open scoped ContDiff Topology
namespace LocalNewtonValidation
set_option maxSynthPendingDepth 10
open YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem lemma715 : Paper.ScaledNewtonCoincidenceClaim ι E :=
  Paper.scaled_newton_coincidence ι E

theorem localConstantsFromPoint (f : E → ℝ) (z : E)
    (hf : ContDiffAt ℝ 3 f z)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    ∃ r m M B : ℝ, 0 < r ∧ 0 < m ∧ 0 < M ∧ 0 < B ∧
      ∀ x ∈ Metric.ball z r, ContDiffAt ℝ 3 f x ∧
        (∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) ∧
        ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B :=
  exists_local_hessian_bounds hf hpos

theorem stationaryIsolation (f : E → ℝ) (z : E)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    ∃ r > 0, ∀ x ∈ Metric.ball z r, gradient f x = 0 ↔ x = z := by
  obtain ⟨r, hr, h⟩ := exists_local_gradient_ne hf hg hpos
  refine ⟨r, hr, fun x hx => ⟨?_, ?_⟩⟩
  · intro he
    by_contra hxz
    exact h x hx hxz he
  · rintro rfl
    exact hg

theorem quadraticContinuousExtension
    (hdim : finrank ℝ E = Fintype.card ι + 1) :
    ContinuousAt (scaledAffineDirection
      (quadraticPotential (ContinuousLinearMap.id ℝ E) 0 0) hdim) 0 := by
  let A := ContinuousLinearMap.id ℝ E
  let f := quadraticPotential A 0 0
  have hs : A.toLinearMap.IsSymmetric := by intro u v; rfl
  have hf : ContDiffAt ℝ 3 f 0 := (quadraticPotential_contDiff A 0 0 3).contDiffAt
  have hg : gradient f 0 = 0 := by
    have h : HasGradientAt f (A 0 + 0) 0 := quadraticPotential_hasFDerivAt A hs 0 0 0
    simpa using h.gradient
  have hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 u u := by
    intro u hu
    rw [quadraticPotential_secondFDeriv A hs]
    change 0 < inner ℝ u u
    exact real_inner_self_pos.mpr hu
  exact (scaledAffineDirection_local_asymptotics hdim hf hg hpos).2.2.2

#print axioms lemma715
#print axioms localConstantsFromPoint
#print axioms stationaryIsolation
#print axioms quadraticContinuousExtension
end LocalNewtonValidation
