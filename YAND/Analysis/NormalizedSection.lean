import YAND.Analysis.RadialRootProperties
import YAND.Analysis.UniformQuadraticSection
import YAND.Analysis.LocalRadialSublevel
open Filter Set Metric
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A constructed radial description of the actual local normalized sublevel sets.
All fields will be derived from the function's C³ jet, rather than assumed by the paper target. -/
structure NormalizedSectionModel (f : E → ℝ) where
  domain : Set (ℝ × E)
  isOpen_domain : IsOpen domain
  contains_zero_sphere : ({0} ×ˢ sphere (0 : E) 1) ⊆ domain
  radius : (ℝ × E) → ℝ
  radius_contDiff : ContDiffOn ℝ 1 radius domain
  ballRadius : ℝ
  ballRadius_pos : 0 < ballRadius
  scaleRadius : ℝ
  scaleRadius_pos : 0 < scaleRadius
  strip_subset : ∀ s : ℝ, |s| < scaleRadius → ∀ θ : E, ‖θ‖ = 1 → (s, θ) ∈ domain
  radius_bounds : ∀ s : ℝ, |s| < scaleRadius → ∀ θ : E, ‖θ‖ = 1 →
    1 < radius (s, θ) ∧ radius (s, θ) < 2
  radius_zero : ∀ θ : E, ‖θ‖ = 1 → radius (0, θ) = Real.sqrt 2
  radius_scale_derivative : ∀ θ : E, ‖θ‖ = 1 →
    HasDerivAt (fun s : ℝ => radius (s, θ))
      (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3) 0
  radial_membership : ∀ s : ℝ, 0 < s → s < scaleRadius →
    ∀ θ : E, ‖θ‖ = 1 → ∀ r : ℝ, 0 ≤ r →
      ((‖s • (r • θ)‖ < ballRadius ∧ f (s • (r • θ)) ≤ s ^ 2) ↔ r ≤ radius (s, θ))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine radial model is obtained from the actual normalized C³ function. -/
theorem exists_normalizedSectionModel {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0)
    (hH : ∀ y : E, fderiv ℝ (fderiv ℝ f) 0 y y = ‖y‖ ^ 2) :
    Nonempty (NormalizedSectionModel f) := by
  obtain ⟨U, hU, hKU, ρ, hρ, he, hi⟩ := exists_radialRoot_near_unitSphere hf hH
  obtain ⟨δ₁, hδ₁, hb⟩ := exists_local_normalized_quadratic_bounds hf h0 hD hH
  obtain ⟨δ₂, hδ₂, hlocal⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by norm_num))
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hbδ (u : E) (hu : ‖u‖ < δ) :
      (1 / 3 : ℝ) * ‖u‖ ^ 2 ≤ f u ∧ f u ≤ (2 / 3 : ℝ) * ‖u‖ ^ 2 :=
    hb u (lt_of_lt_of_le hu (min_le_left δ₁ δ₂))
  have hfδ (u : E) (hu : ‖u‖ < δ) : ContDiffAt ℝ 2 f u := by
    have hu₂ : dist u 0 < δ₂ := by
      rw [dist_zero_right]
      exact lt_of_lt_of_le hu (min_le_right δ₁ δ₂)
    exact (hlocal hu₂).of_le (by norm_num)
  obtain ⟨I, V, hI, hV, h0I, hSV, hIV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_sphere (0 : E) 1) hU hKU
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (h0I (mem_singleton (0 : ℝ))))
  let η := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (half_pos hδ)
  have hstrip (s : ℝ) (hs : |s| < η) (θ : E) (hθ : ‖θ‖ = 1) : (s, θ) ∈ U := by
    apply hIV
    constructor
    · apply hεI
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using
        lt_of_lt_of_le hs (min_le_left ε (δ / 2))
    · exact hSV (by simpa only [mem_sphere, dist_zero_right] using hθ)
  have hzero (θ : E) (hθ : ‖θ‖ = 1) : ((0 : ℝ), θ) ∈ U := by
    apply hstrip 0 (by simpa using hη) θ hθ
  have hunit (θ : E) (hθ : ‖θ‖ = 1) : fderiv ℝ (fderiv ℝ f) 0 θ θ = 1 := by
    rw [hH, hθ]
    norm_num
  refine ⟨{
    domain := U
    isOpen_domain := hU
    contains_zero_sphere := hKU
    radius := ρ
    radius_contDiff := hρ
    ballRadius := δ
    ballRadius_pos := hδ
    scaleRadius := η
    scaleRadius_pos := hη
    strip_subset := hstrip
    radius_bounds := ?_
    radius_zero := ?_
    radius_scale_derivative := ?_
    radial_membership := ?_ }⟩
  · intro s hs θ hθ
    exact (he (s, θ) (hstrip s hs θ hθ)).1
  · intro θ hθ
    have hh := he (0, θ) (hzero θ hθ)
    exact quadraticTaylorKernel_root_zero θ (hunit θ hθ) (by linarith [hh.1.1]) hh.2
  · intro θ hθ
    apply radialRoot_hasDerivAt hf θ (hunit θ hθ) hU (hzero θ hθ) hρ
    · have hh := (he (0, θ) (hzero θ hθ)).1.1
      linarith
    · exact fun p hp => (he p hp).2
  · intro s hs hsη θ hθ r hr
    have hp := hstrip s (by simpa only [abs_of_pos hs] using hsη) θ hθ
    have hsδ : 2 * s < δ := by
      have := lt_of_lt_of_le hsη (min_le_right ε (δ / 2))
      linarith
    exact local_radial_sublevel_iff hs hsδ hfδ h0 hD hbδ θ hθ (he (s, θ) hp).1
      (fun a ha => (hi (s, θ) hp a ha).2.1) hr

end YAND
