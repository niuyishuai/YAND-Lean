import YAND
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace HessianValidation
set_option maxSynthPendingDepth 10
open YAND

theorem quadraticStandardOperators {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) (b : E) (c : ℝ) (x : E) :
    gradient (quadraticPotential A b c) x = A x + b ∧
      hessianOperator (quadraticPotential A b c) x = A ∧
      thirdHessianOperator (quadraticPotential A b c) x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : HasGradientAt (quadraticPotential A b c) (A x + b) x :=
      quadraticPotential_hasFDerivAt A hA b c x
    exact h.gradient
  · apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [hessianOperator_inner, quadraticPotential_secondFDeriv A hA]
    rfl
  · apply norm_eq_zero.mp
    rw [thirdHessianOperator_norm, quadraticPotential_thirdFDeriv A hA, norm_zero]

theorem sharpThreeDimensionalTrace :
    |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap| =
      3 * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))‖ := by
  change |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (LinearMap.id)| = _
  simp

theorem emptyTraceContraction {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : OrthonormalBasis Empty ℝ E)
    (Q : E →L[ℝ] E) (T : F →L[ℝ] E →L[ℝ] E) : operatorTraceContraction b Q T = 0 := by
  apply norm_eq_zero.mp
  have h : ‖operatorTraceContraction b Q T‖ ≤ 0 := by
    simpa using operatorTraceContraction_norm_le b Q T
  exact le_antisymm h (norm_nonneg _)

theorem actualTangentMatrix {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {f : E → ℝ} {x g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hf : ContDiffAt ℝ 2 f x) :
    LinearMap.toMatrix (normalTangentOrthonormalBasis hg hb).toBasis
      (normalTangentOrthonormalBasis hg hb).toBasis (tangentHessianOperator f x g).toLinearMap =
      levelTangentHessian (normalCoordinateFunction b f x) 0 :=
  tangentHessianOperator_matrix hg hb hf

theorem cubicContractionConstant {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x g : E) (b : OrthonormalBasis ι ℝ (gradientTangentSpace g))
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g) {m B : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ)
    (hB : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B) :
    ‖operatorTraceContraction b Q.symm.toContinuousLinearMap (tangentThirdOperator f x g)‖ ≤
      (Fintype.card ι : ℝ) * B / m := by
  have h := tangentCubicContraction_bound f x g b Q hm hQ
  calc
    _ ≤ (Fintype.card ι : ℝ) / m * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := h
    _ ≤ (Fintype.card ι : ℝ) / m * B := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

#print axioms quadraticStandardOperators
#print axioms sharpThreeDimensionalTrace
#print axioms emptyTraceContraction
#print axioms actualTangentMatrix
#print axioms cubicContractionConstant
end HessianValidation
