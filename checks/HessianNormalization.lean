import YAND
import YAND.AffineGeometry.QuadraticPotential

noncomputable section
open scoped InnerProductSpace ContDiff
namespace HessianNormalizationValidation
open YAND

theorem zeroDimensional :
    ∃ A : EuclideanSpace ℝ (Fin 0) ≃L[ℝ] EuclideanSpace ℝ (Fin 0),
      ∀ x, ⟪A x, A x⟫_ℝ = ‖x‖ ^ 2 := by
  simpa using exists_positiveOperator_normalization
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0)))
    (by intro x y; rfl) (by intro x hx; exact (hx (Subsingleton.elim x 0)).elim)

/-- A non-unit actual Hessian is normalized and produces a radial model. -/
theorem doubledQuadratic :
    let H := (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      Nonempty (NormalizedSectionModel (quadraticPotential H 0 0 ∘ A)) := by
  dsimp only
  let H := (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hsym : H.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪(2 : ℝ) • x, y⟫_ℝ = ⟪x, (2 : ℝ) • y⟫_ℝ
    simp [real_inner_smul_left, real_inner_smul_right]
  have hf := (quadraticPotential_contDiff H 0 0 3).contDiffAt (x := 0)
  have h0 : quadraticPotential H 0 0 0 = 0 := by simp [quadraticPotential]
  have hD : fderiv ℝ (quadraticPotential H 0 0) 0 = 0 := by
    rw [(quadraticPotential_hasFDerivAt H hsym 0 0 0).fderiv]
    simp
  have hp (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
      0 < fderiv ℝ (fderiv ℝ (quadraticPotential H 0 0)) 0 x x := by
    rw [quadraticPotential_secondFDeriv H hsym]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change 0 < ⟪(2 : ℝ) • x, x⟫_ℝ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr hx
    positivity
  obtain ⟨A, _, _, _, _, hm⟩ := exists_positiveHessian_sectionModel hf h0 hD hp
  exact ⟨A, hm⟩

theorem actualThirdPullback {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : ContDiffAt ℝ 3 f 0) (u v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ A))) 0 u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 (A u) (A v) (A w) := by
  simpa using thirdFDeriv_comp_continuousLinearMap A (x := 0) (by simpa using hf) u v w

end HessianNormalizationValidation
#print axioms HessianNormalizationValidation.zeroDimensional
#print axioms HessianNormalizationValidation.doubledQuadratic
#print axioms HessianNormalizationValidation.actualThirdPullback
