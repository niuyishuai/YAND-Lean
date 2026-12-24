import YAND

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace LevelNormalValidation
open YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actualFormula
    {f : (ι → ℝ) × ℝ → ℝ} {ψ : (ι → ℝ) → ℝ} {z : (ι → ℝ) × ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f z) (hψ : ContDiffAt ℝ 3 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : 0 < q)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z)
    (hH : IsUnit (levelTangentHessian f z).det) :
    (- (affineGraphScale (coordinateHessian ψ z.1))⁻¹) • graphAffineNormal ψ z.1 =
      ((levelTangentHessian f z)⁻¹ *ᵥ
        (levelMixedHessian f z - (q / (Fintype.card ι + 2)) •
          fun k => trace ((levelTangentHessian f z)⁻¹ * levelTangentThird f z k)), -1) :=
  normalAligned_graphAffineNormal hf hψ hz hq.ne' hD hDψ he hH

theorem constructedGraph
    {f : (ι → ℝ) × ℝ → ℝ} {z : (ι → ℝ) × ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f z) (hq : 0 < q)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hH : IsUnit (levelTangentHessian f z).det) :
    ∃ ψ : (ι → ℝ) → ℝ, ψ z.1 = z.2 ∧ ContDiffAt ℝ 3 ψ z.1 ∧
      (∀ᶠ y in 𝓝 z, f y = f z ↔ ψ y.1 = y.2) ∧
      (- (affineGraphScale (coordinateHessian ψ z.1))⁻¹) • graphAffineNormal ψ z.1 =
        levelAffineDirection f z q := by
  obtain ⟨ψ, hz, hψ, _, _, hiff, _, hn, _⟩ := exists_normalAligned_graphAffineNormal hf hq hD hH
  exact ⟨ψ, hz, hψ, hiff, hn⟩

private def H : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, -3]

private theorem hH : IsUnit H.det := by
  norm_num [H, Matrix.det_fin_two]

private theorem hs : H.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H]

theorem indefiniteMixedContribution :
    trace (H⁻¹ * ((5 : ℝ) • H + vecMulVec (H *ᵥ Pi.single 0 1) ![5, 7] +
      vecMulVec ![5, 7] (H *ᵥ Pi.single 0 1))) = 20 := by
  convert trace_implicitHessian_correction hH hs ![5, 7] 0 using 1 <;> norm_num

theorem indefiniteThirdContraction (T : Matrix (Fin 2) (Fin 2) ℝ) :
    trace (((-(2 : ℝ)⁻¹) • H)⁻¹ *
      ((-(2 : ℝ)⁻¹) • T + ((2 : ℝ)⁻¹)^2 •
        ((5 : ℝ) • H + vecMulVec (H *ᵥ Pi.single 0 1) ![5, 7] +
        vecMulVec ![5, 7] (H *ᵥ Pi.single 0 1)))) = trace (H⁻¹ * T) - 10 := by
  convert trace_implicitHessian_third hH (by norm_num : (2 : ℝ) ≠ 0) hs T ![5, 7] 0 using 1 <;> norm_num

#print axioms actualFormula
#print axioms constructedGraph
#print axioms indefiniteMixedContribution
#print axioms indefiniteThirdContraction
end LevelNormalValidation
