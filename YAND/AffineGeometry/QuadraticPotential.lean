import YAND.AffineGeometry.GradientTangent
import Mathlib.Analysis.InnerProductSpace.Symmetric

open Module
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic objective in paper Thm 3.1. -/
noncomputable def quadraticPotential (A : E →L[ℝ] E) (b : E) (c : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c

theorem quadraticPotential_contDiff (A : E →L[ℝ] E) (b : E) (c : ℝ)
    (n : WithTop ℕ∞) : ContDiff ℝ n (quadraticPotential A b c) := by
  exact ((contDiff_const.mul (contDiff_id.inner ℝ A.contDiff)).add
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

theorem quadraticPotential_hasFDerivAt (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) (b : E) (c : ℝ) (x : E) :
    HasFDerivAt (quadraticPotential A b c) (innerSL ℝ (A x + b)) x := by
  have h := ((((hasFDerivAt_id x).inner ℝ A.hasFDerivAt).const_mul (1 / 2)).add
    (innerSL ℝ b).hasFDerivAt).add_const c
  convert h using 1
  · rfl
  · ext u
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      inner_add_left, smul_eq_mul, id_eq]
    have hs : ⟪A x, u⟫_ℝ = ⟪x, A u⟫_ℝ := hA x u
    have hc := real_inner_comm u (A x)
    linarith

theorem quadraticPotential_secondFDeriv (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) (b : E) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (quadraticPotential A b c)) x = (innerSL ℝ).comp A := by
  have he : fderiv ℝ (quadraticPotential A b c) = (fun y => innerSL ℝ (A y + b)) := by
    funext y
    exact (quadraticPotential_hasFDerivAt A hA b c y).fderiv
  rw [he]
  exact ((innerSL ℝ).hasFDerivAt.comp x (A.hasFDerivAt.add_const b)).fderiv

theorem quadraticPotential_thirdFDeriv (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) (b : E) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (quadraticPotential A b c))) x = 0 := by
  have he : fderiv ℝ (fderiv ℝ (quadraticPotential A b c)) =
      (fun _ => (innerSL ℝ).comp A) := by
    funext y
    exact quadraticPotential_secondFDeriv A hA b c y
  rw [he]
  simp

theorem positiveOperator_injective {A : E →L[ℝ] E}
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) : Function.Injective A := by
  intro u v huv
  by_cases hsub : u - v = 0
  · exact sub_eq_zero.mp hsub
  · have hp := hpos (u - v) hsub
    have hz : A (u - v) = 0 := by simp [huv]
    simp [hz] at hp

/-- The inverse is obtained from positivity and finite dimension. -/
noncomputable def positiveOperatorEquiv [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo A.toLinearMap (positiveOperator_injective hpos)).toContinuousLinearEquiv

@[simp] theorem positiveOperatorEquiv_apply [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) (u : E) :
    positiveOperatorEquiv A hpos u = A u := rfl

theorem quadraticPotential_tangent_nondegenerate (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) (hpos : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ)
    (b : E) (c : ℝ) (z g : E) :
    (gradientTangentHessian (quadraticPotential A b c) z g).Nondegenerate := by
  constructor
  · intro u hu
    by_contra hn
    have hp := hpos u.val (fun h => hn (Subtype.ext h))
    have h := hu u
    change fderiv ℝ (fderiv ℝ (quadraticPotential A b c)) z u.val u.val = 0 at h
    rw [quadraticPotential_secondFDeriv A hA] at h
    exact hp.ne' h
  · intro u hu
    by_contra hn
    have hp := hpos u.val (fun h => hn (Subtype.ext h))
    have h := hu u
    change fderiv ℝ (fderiv ℝ (quadraticPotential A b c)) z u.val u.val = 0 at h
    rw [quadraticPotential_secondFDeriv A hA] at h
    exact hp.ne' h

end YAND

