import YAND.AffineGeometry.ImplicitSublevel
import YAND.AffineGeometry.ImplicitGraphSecond

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A genuine local positive graph potential for the same level set and sublevel side. -/
theorem exists_normalAligned_sectionPotential {f : E × ℝ → ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hq : 0 < q)
    (hD : fderiv ℝ f 0 = q • ContinuousLinearMap.snd ℝ E ℝ)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 (u, 0) (u, 0)) :
    ∃ Φ : E → ℝ, Φ 0 = 0 ∧ ContDiffAt ℝ 3 Φ 0 ∧ fderiv ℝ Φ 0 = 0 ∧
      (∀ u v : E, fderiv ℝ (fderiv ℝ Φ) 0 u v =
        fderiv ℝ (fderiv ℝ f) 0 (u, 0) (v, 0) / q) ∧
      (∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ Φ) 0 u u) ∧
      (∀ᶠ u in 𝓝 0, f (u, -Φ u) = f 0) ∧
      ∀ᶠ p : E × ℝ in 𝓝 0, f p ≤ f 0 ↔ p.2 ≤ -Φ p.1 := by
  obtain ⟨ψ, hψ0, hψ, hDψ, he, hside⟩ := exists_normalAligned_sublevelGraph hf hq hD
  let Φ : E → ℝ := fun u => -ψ u
  have hΦ : ContDiffAt ℝ 3 Φ 0 := hψ.neg
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hψ0]
  have hΦD : fderiv ℝ Φ 0 = 0 := by simp [Φ, fderiv_fun_neg, hDψ]
  have hDD : fderiv ℝ (fderiv ℝ Φ) 0 = -fderiv ℝ (fderiv ℝ ψ) 0 := by
    have heD : fderiv ℝ Φ = (fun x => -fderiv ℝ ψ x) := by
      funext x
      exact fderiv_fun_neg
    rw [heD, fderiv_fun_neg]
  have hΦH (u v : E) : fderiv ℝ (fderiv ℝ Φ) 0 u v =
      fderiv ℝ (fderiv ℝ f) 0 (u, 0) (v, 0) / q := by
    have h := normalAligned_implicitGraph_secondFDeriv (hf.of_le (by norm_num))
      (hψ.of_le (by norm_num)) hψ0 hq.ne' hD hDψ he u v
    change fderiv ℝ (fderiv ℝ ψ) 0 u v =
      -fderiv ℝ (fderiv ℝ f) 0 (u, 0) (v, 0) / q at h
    rw [hDD]
    change -(fderiv ℝ (fderiv ℝ ψ) 0 u v) = _
    rw [h]
    ring
  refine ⟨Φ, hΦ0, hΦ, hΦD, hΦH, ?_, ?_, ?_⟩
  · intro u hu
    rw [hΦH]
    exact div_pos (hpos u hu) hq
  · simpa only [Φ, neg_neg] using he
  · simpa only [Φ, neg_neg] using hside

end YAND
