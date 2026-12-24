import YAND
import YAND.AffineGeometry.QuadraticPotential

open Set
open scoped ContDiff InnerProductSpace
namespace RadialSectionValidation
open YAND

theorem normalizedSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0)
    (hH : ∀ y : E, fderiv ℝ (fderiv ℝ f) 0 y y = ‖y‖ ^ 2) :
    Nonempty (NormalizedSectionModel f) :=
  exists_normalizedSectionModel hf h0 hD hH

set_option backward.isDefEq.respectTransparency false in
theorem quadraticSection :
    Nonempty (NormalizedSectionModel
      (quadraticPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 0)) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hA : A.toLinearMap.IsSymmetric := by intro x y; rfl
  apply exists_normalizedSectionModel
    (quadraticPotential_contDiff A 0 0 3).contDiffAt
  · simp [quadraticPotential]
  · rw [(quadraticPotential_hasFDerivAt A hA 0 0 0).fderiv]
    simp [A]
  · intro y
    rw [quadraticPotential_secondFDeriv A hA]
    change ⟪y, y⟫_ℝ = ‖y‖ ^ 2
    exact real_inner_self_eq_norm_sq y

set_option backward.isDefEq.respectTransparency false in
theorem quadraticZeroCubicRadius :
    ∃ M : NormalizedSectionModel
        (quadraticPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 0),
      ∀ θ : EuclideanSpace ℝ (Fin 2), ‖θ‖ = 1 →
        HasDerivAt (fun s : ℝ => M.radius (s, θ)) (0 : ℝ) 0 := by
  obtain ⟨M⟩ := quadraticSection
  refine ⟨M, ?_⟩
  intro θ hθ
  have hh := M.radius_scale_derivative θ hθ
  have hA : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap.IsSymmetric := by
    intro x y
    rfl
  rw [quadraticPotential_thirdFDeriv _ hA] at hh
  simpa using hh

end RadialSectionValidation
#print axioms RadialSectionValidation.normalizedSection
#print axioms RadialSectionValidation.quadraticSection
#print axioms RadialSectionValidation.quadraticZeroCubicRadius
