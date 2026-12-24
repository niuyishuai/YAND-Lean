import YAND
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace FullSectionValidation
open YAND
abbrev V := EuclideanSpace ℝ (Fin 2)

theorem uniformBound {Φ : V → ℝ} (A : V ≃L[ℝ] V)
    (m : NormalizedSectionModel (Φ ∘ A)) {s : ℝ} (hs : 0 < s)
    (hsmall : s < m.scaleRadius) {x : V}
    (hx : x ∈ linearLocalSublevel Φ A m.ballRadius (s ^ 2)) :
    ‖x‖ ≤ 2 * ‖A.toContinuousLinearMap‖ * s := by
  have h := m.linearLocalSublevel_norm_le A hs hsmall hx
  nlinarith

theorem entireSectionCentroid {Φ : V → ℝ} (A : V ≃L[ℝ] V)
    (m : NormalizedSectionModel (Φ ∘ A)) (F : V × ℝ → ℝ)
    (hΦ : ContDiffAt ℝ 3 Φ 0) (b : OrthonormalBasis (Fin 2) ℝ V)
    (hside : ∀ᶠ p : V × ℝ in 𝓝 0, F p ≤ F 0 ↔ p.2 ≤ -Φ p.1)
    (hloc : ∀ U ∈ 𝓝 (0 : V × ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ u : V, F (u, -h) ≤ F 0 → (u, -h) ∈ U) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, MeasurableSet {u : V | F (u, -h) ≤ F 0} ∧
      0 < volume {u : V | F (u, -h) ≤ F 0} ∧ volume {u : V | F (u, -h) ≤ F 0} < ⊤ ∧
      IntegrableOn (fun u : V => u) {u : V | F (u, -h) ≤ F 0}) ∧
    Tendsto (fun h : ℝ => h⁻¹ • (⨍ u in {u : V | F (u, -h) ≤ F 0}, u)) (𝓝[>] 0)
      (𝓝 (A ((-1 / 4 : ℝ) •
        ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ (Φ ∘ A))) 0 (b i) (b j) (b j)) • b i))) := by
  constructor
  · exact m.fullSection_eventually_hasMoments A F hside hloc
  · simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) + 2 = 4 by norm_num] using
      m.fullSection_centroid_height_tendsto_trace A F hΦ b hside hloc

end FullSectionValidation
#print axioms FullSectionValidation.uniformBound
#print axioms FullSectionValidation.entireSectionCentroid
