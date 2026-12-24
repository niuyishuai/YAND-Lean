import YAND
import YAND.AffineGeometry.QuadraticPotential

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace ScaledNewtonValidation
set_option maxSynthPendingDepth 10
open YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualCubicError (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hf : ContDiffAt ℝ 3 f x)
    {m : ℝ} (hm : 0 < m)
    (hH : ∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) :
    ‖scaledAffineDirection f hdim x - newtonDirection f x‖ ≤
      Fintype.card ι * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ * ‖gradient f x‖ ^ 2 /
        ((Fintype.card ι + 2) * m ^ 3) :=
  scaledAffineDirection_error_bound f x hdim hf hm hH

theorem stationaryExtension (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : gradient f x = 0) :
    scaledAffineDirection f hdim x = 0 ∧ newtonDirection f x = 0 := by
  simp [scaledAffineDirection_of_stationary f hdim x hg, newtonDirection, hg]

theorem isotropicQuadraticScaledStep (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) :
    scaledAffineDirection (quadraticPotential (ContinuousLinearMap.id ℝ E) 0 0) hdim x = -x := by
  let A := ContinuousLinearMap.id ℝ E
  let f := quadraticPotential A 0 0
  have hs : A.toLinearMap.IsSymmetric := by intro u v; rfl
  have hf : ContDiffAt ℝ 3 f x := (quadraticPotential_contDiff A 0 0 3).contDiffAt
  have hco : ∀ u : E, (1 : ℝ) * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u := by
    intro u
    rw [quadraticPotential_secondFDeriv A hs]
    change 1 * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ
    simp
  have hb := scaledAffineDirection_error_bound f x hdim hf (by norm_num : (0 : ℝ) < 1) hco
  rw [quadraticPotential_thirdFDeriv A hs] at hb
  have he : scaledAffineDirection f hdim x = newtonDirection f x := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using hb) (norm_nonneg _)
  have hgrad : gradient f x = x := by
    have h : HasGradientAt f (A x + 0) x := quadraticPotential_hasFDerivAt A hs 0 0 x
    simpa [A] using h.gradient
  have hH : hessianOperator f x = A := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [hessianOperator_inner, quadraticPotential_secondFDeriv A hs]
    rfl
  change scaledAffineDirection f hdim x = _
  rw [he, newtonDirection, hH, hgrad]
  simp [A]

#print axioms actualCubicError
#print axioms stationaryExtension
#print axioms isotropicQuadraticScaledStep
end ScaledNewtonValidation
