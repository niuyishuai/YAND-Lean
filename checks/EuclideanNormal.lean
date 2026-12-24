import YAND
import Mathlib.Tactic.FinCases

open Module

open Bundle Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace EuclideanNormalValidation

theorem currentNormal (ι M : Type*) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] :
    YAND.Paper.EuclideanNormalClaim ι M := YAND.Paper.euclidean_normal ι M

private def normal : (Fin 1 ⊕ Unit) → ℝ := Pi.single (Sum.inr ()) 1
private def tangent : (Fin 1 ⊕ Unit) → ℝ := Pi.single (Sum.inl 0) 1
private noncomputable def P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private noncomputable def L : (Fin 1 → ℝ) →L[ℝ] ((Fin 1 ⊕ Unit) → ℝ) :=
  P.smulRight (2 • tangent)
private noncomputable def N : (Fin 1 → ℝ) →L[ℝ] ((Fin 1 ⊕ Unit) → ℝ) := P.smulRight normal
private noncomputable def curve (x : Fin 1 → ℝ) : (Fin 1 ⊕ Unit) → ℝ := L x + (P x) ^ 2 • normal

private theorem curve_derivative (x : Fin 1 → ℝ) : fderiv ℝ curve x = L + (2 * P x) • N := by
  have h := (L.hasFDerivAt (x := x)).add ((P.hasFDerivAt (x := x)).pow 2 |>.smul_const normal)
  change fderiv ℝ (⇑L + fun y => P y ^ 2 • normal) x = _
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  simp [N, smul_smul]

private theorem curve_second :
    fderiv ℝ (fderiv ℝ curve) 0 = ((2 : ℝ) • P).smulRight N := by
  have he : fderiv ℝ curve = fun x => L + (2 * P x) • N := funext curve_derivative
  rw [he]
  have h := (((P.hasFDerivAt (x := 0)).const_mul 2).smul_const N)
  simpa only [fderiv_const_add] using h.fderiv

/-- X(t)=(2t,t²): the non-unit tangent coordinate gives K=2/4=1/2. -/
theorem nonunitParabolaCurvature : YAND.euclideanGaussKronecker curve 0 normal = 1 / 2 := by
  have hG : YAND.euclideanTangentGram (fderiv ℝ curve 0) = !![4] := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [YAND.euclideanTangentGram, curve_derivative, L, P, tangent,
      ContinuousLinearMap.smulRight_apply, dotProduct, Fintype.sum_sum_type]
  have hH : YAND.euclideanSecondFundamentalMatrix curve 0 normal = !![2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [YAND.euclideanSecondFundamentalMatrix, curve_second]
    norm_num [N, P, normal, ContinuousLinearMap.smulRight_apply, dotProduct,
      Fintype.sum_sum_type]
  rw [YAND.euclideanGaussKronecker_eq, hH, hG]
  norm_num [Matrix.det_fin_one]

theorem curvatureProduct (ι : Type*) [Fintype ι] [DecidableEq ι]
    (G H : Matrix ι ι ℝ) (hG : G.PosDef) (hH : H.PosDef) :
    ∃ k : Fin (Fintype.card ι) → ℝ, (∀ i, 0 < k i) ∧
      (G⁻¹ * H).det = ∏ i, k i := by
  obtain ⟨_, k, hp, _, _, hd⟩ := YAND.positive_generalized_spectral_basis hG hH
  exact ⟨k, hp, hd⟩

theorem surfaceNormalCoefficient
    (X : (Fin 2 → ℝ) → ((Fin 2 ⊕ Unit) → ℝ)) (x : Fin 2 → ℝ)
    (hi : Function.Injective (fderiv ℝ X x)) (ν : (Fin 2 ⊕ Unit) → ℝ)
    (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ fderiv ℝ X x u = 0)
    (hθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) ν).det)
    (hII : (YAND.euclideanSecondFundamentalMatrix X x ν).PosDef)
    (s : YAND.AffineTransversal (fderiv ℝ X x))
    (hsθ : 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) s.vector).det)
    (hsv : (YAND.transversalFrameMatrix (fderiv ℝ X x) s.vector).det =
      Real.sqrt |(YAND.parametricFundamentalMatrix s).det|) :
    ν ⬝ᵥ s.vector = (YAND.euclideanGaussKronecker X x ν) ^ (1 / 4 : ℝ) := by
  simpa using (YAND.euclidean_volume_normal_coefficient X x hi ν hn ho hθ hII s hsθ hsv).1

end EuclideanNormalValidation
#print axioms EuclideanNormalValidation.currentNormal
#print axioms EuclideanNormalValidation.nonunitParabolaCurvature
#print axioms EuclideanNormalValidation.curvatureProduct
#print axioms EuclideanNormalValidation.surfaceNormalCoefficient
