import YAND
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace SublevelGraphValidation
open YAND

/-- A genuine linear height function exercises the sublevel side, without ellipticity. -/
theorem linearHeight : ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ 3 ψ 0 ∧
    fderiv ℝ ψ 0 = 0 ∧ (∀ᶠ u in 𝓝 0, ψ u = 0) ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, p.2 ≤ 0 ↔ p.2 ≤ ψ p.1 := by
  simpa using exists_normalAligned_sublevelGraph
    (f := (ContinuousLinearMap.snd ℝ ℝ ℝ)) (q := 1)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt (by norm_num)
    (by rw [one_smul]; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv)

theorem actualPositivePotential {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hq : 0 < q)
    (hD : fderiv ℝ f 0 = q • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hp : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) 0 (u, 0) (u, 0)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      Φ 0 = 0 ∧ ContDiffAt ℝ 3 Φ 0 ∧ fderiv ℝ Φ 0 = 0 ∧
      (∀ u v, fderiv ℝ (fderiv ℝ Φ) 0 u v =
        fderiv ℝ (fderiv ℝ f) 0 (u, 0) (v, 0) / q) ∧
      (∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ Φ) 0 u u) ∧
      (∀ᶠ u in 𝓝 0, f (u, -Φ u) = f 0) ∧
      ∀ᶠ p in 𝓝 0, f p ≤ f 0 ↔ p.2 ≤ -Φ p.1 :=
  exists_normalAligned_sectionPotential hf hq hD hp

end SublevelGraphValidation
#print axioms SublevelGraphValidation.linearHeight
#print axioms SublevelGraphValidation.actualPositivePotential
