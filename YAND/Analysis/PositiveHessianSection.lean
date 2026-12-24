import YAND.Analysis.HessianNormalization
import YAND.Analysis.HigherLinearPullback
import YAND.Analysis.NormalizedSection

noncomputable section
open scoped ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A positive actual Hessian gives normalized local coordinates and the actual radial model. -/
theorem exists_positiveHessian_sectionModel {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0)
    (hpos : ∀ x : E, x ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 x x) :
    ∃ A : E ≃L[ℝ] E,
      ContDiffAt ℝ 3 (f ∘ A) 0 ∧ (f ∘ A) 0 = 0 ∧ fderiv ℝ (f ∘ A) 0 = 0 ∧
      (∀ x : E, fderiv ℝ (fderiv ℝ (f ∘ A)) 0 x x = ‖x‖ ^ 2) ∧
      Nonempty (NormalizedSectionModel (f ∘ A)) := by
  obtain ⟨A, hA⟩ := exists_hessian_normalization (hf.of_le (by norm_num)) hpos
  have hfA : ContDiffAt ℝ 3 f (A 0) := by simpa using hf
  have hc : ContDiffAt ℝ 3 (f ∘ A) 0 := hfA.comp 0 A.contDiff.contDiffAt
  have hz : (f ∘ A) 0 = 0 := by simpa using h0
  have hd : fderiv ℝ (f ∘ A) 0 = 0 := by
    rw [fderiv_comp 0 (hfA.differentiableAt (by norm_num)) A.differentiableAt,
      map_zero, hD]
    simp
  have hH (x : E) : fderiv ℝ (fderiv ℝ (f ∘ A)) 0 x x = ‖x‖ ^ 2 := by
    have he := secondFDeriv_comp_continuousLinearMap A.toContinuousLinearMap (f := f)
      (x := 0) (by simpa using hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)) x x
    calc
      fderiv ℝ (fderiv ℝ (f ∘ A)) 0 x x =
          fderiv ℝ (fderiv ℝ f) 0 (A x) (A x) := by simpa using he
      _ = ‖x‖ ^ 2 := hA x
  exact ⟨A, hc, hz, hd, hH, exists_normalizedSectionModel hc hz hd hH⟩

end YAND
