import YAND.AffineGeometry.EuclideanFundamental
open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Volume compatibility fixes the Euclidean normal coefficient in arbitrary coordinates. -/
theorem euclidean_volume_normal_coefficient
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (hi : Function.Injective (fderiv ℝ X x)) (ν : (ι ⊕ Unit) → ℝ)
    (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ fderiv ℝ X x u = 0)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) ν).det)
    (hII : (euclideanSecondFundamentalMatrix X x ν).PosDef)
    (s : AffineTransversal (fderiv ℝ X x))
    (hsθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) s.vector).det)
    (hsv : (transversalFrameMatrix (fderiv ℝ X x) s.vector).det =
      Real.sqrt |(parametricFundamentalMatrix s).det|) :
    ν ⬝ᵥ s.vector = (euclideanGaussKronecker X x ν) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) ∧
    ∃ Z : ι → ℝ, s.vector =
      (euclideanGaussKronecker X x ν) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) • ν + fderiv ℝ X x Z := by
  let t := euclideanNormalTransversal (fderiv ℝ X x) hi ν hn ho
  let a := t.conormal s.vector
  let Z := t.tangentProjection s.vector
  have hs : s.vector = a • t.vector + fderiv ℝ X x Z := by
    simpa only [a, Z, add_comm] using (t.decomposition s.vector).symm
  have hf : (transversalFrameMatrix (fderiv ℝ X x) s.vector).det =
      a * (transversalFrameMatrix (fderiv ℝ X x) ν).det := by
    rw [hs, transversalFrameMatrix_det_change]
    rfl
  have ha : 0 < a := by
    rw [hf] at hsθ
    nlinarith
  have hm : parametricFundamentalMatrix s = a⁻¹ • euclideanSecondFundamentalMatrix X x ν := by
    rw [← euclideanSecondFundamentalMatrix_eq X x hi ν hn ho]
    ext i j
    change fundamentalFormAt s (Pi.single i 1) (Pi.single j 1) =
      a⁻¹ * fundamentalFormAt t (Pi.single i 1) (Pi.single j 1)
    rw [fundamentalFormAt_change t s ha.ne' Z hs]
    ring
  have hv : a * (transversalFrameMatrix (fderiv ℝ X x) ν).det =
      Real.sqrt |(a⁻¹ • euclideanSecondFundamentalMatrix X x ν).det| := by
    rw [← hf, ← hm]
    exact hsv
  have hscale := affineTransversalScale_unique_of_volume
    (isUnit_iff_ne_zero.mpr hII.det_pos.ne') ha hθ hv
  have he : a = (euclideanGaussKronecker X x ν) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) := by
    rw [affineTransversalScale, abs_of_pos hII.det_pos,
      euclideanNormal_frame_det_sq (fderiv ℝ X x) ν hn ho,
      ← euclideanGaussKronecker_eq] at hscale
    exact hscale
  refine ⟨?_, Z, ?_⟩
  · rw [← euclideanNormalTransversal_conormal (fderiv ℝ X x) hi ν hn ho]
    exact he
  · rw [he] at hs
    exact hs

theorem IsParametricBlaschkeFieldOn.euclidean_normal_coefficient
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) {x : ι → ℝ} (hx : x ∈ U)
    (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ fderiv ℝ X x u = 0)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) ν).det)
    (hII : (euclideanSecondFundamentalMatrix X x ν).PosDef) :
    0 < euclideanGaussKronecker X x ν ∧
    ν ⬝ᵥ η x = (euclideanGaussKronecker X x ν) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) ∧
    ∃ Z : ι → ℝ, η x =
      (euclideanGaussKronecker X x ν) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) • ν + fderiv ℝ X x Z := by
  obtain ⟨_, s, hs, hp, hv, _⟩ := hη x hx
  have hh := euclidean_volume_normal_coefficient X x s.tangent_injective ν hn ho hθ hII s hp hv
  rw [hs] at hh
  exact ⟨euclideanGaussKronecker_pos X x s.tangent_injective ν hn ho hII, hh⟩

end YAND
