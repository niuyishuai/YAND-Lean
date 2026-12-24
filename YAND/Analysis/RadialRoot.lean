import YAND.Analysis.CompactMonotoneRoot
import YAND.Analysis.QuadraticRadius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual radial level equation of the regularized section. -/
noncomputable def radialLevel (f : E → ℝ) (p : (ℝ × E) × ℝ) : ℝ :=
  1 - quadraticTaylorKernel f p.1.1 (p.2 • p.1.2)

set_option backward.isDefEq.respectTransparency false in
theorem contDiffAt_radialLevel_zero {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (θ : E) (r : ℝ) :
    ContDiffAt ℝ 1 (radialLevel f) (((0 : ℝ), θ), r) := by
  have hp : ContDiffAt ℝ 1 (fun p : (ℝ × E) × ℝ => (p.1.1, p.2 • p.1.2))
      (((0 : ℝ), θ), r) := by fun_prop
  have hq : ContDiffAt ℝ 1
      (fun p : (ℝ × E) × ℝ => quadraticTaylorKernel f p.1.1 (p.2 • p.1.2))
      (((0 : ℝ), θ), r) :=
    ContDiffAt.fun_comp (𝕜 := ℝ) (g := fun q : ℝ × E => quadraticTaylorKernel f q.1 q.2)
      (f := fun p : (ℝ × E) × ℝ => (p.1.1, p.2 • p.1.2))
      (((0 : ℝ), θ), r) (contDiffAt_quadraticTaylorKernel_zero hf (r • θ)) hp
  exact contDiffAt_const.sub hq

theorem radialLevel_fderiv_radius_zero {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (θ : E) (r : ℝ) :
    fderiv ℝ (radialLevel f) (((0 : ℝ), θ), r) (0, 1) =
      -(r * fderiv ℝ (fderiv ℝ f) 0 θ θ) := by
  have hF := ((contDiffAt_radialLevel_zero hf θ r).differentiableAt (by norm_num)).hasFDerivAt
  have hr : HasDerivAt (fun s : ℝ => radialLevel f (((0 : ℝ), θ), s))
      (fderiv ℝ (radialLevel f) (((0 : ℝ), θ), r) (0, 1)) r :=
    hF.comp_hasDerivAt_of_eq r
      ((hasDerivAt_const r (((0 : ℝ), θ))).prodMk (hasDerivAt_id r)) rfl
  exact hr.unique ((quadraticTaylorKernel_hasDerivAt_radius_zero f r θ).const_sub 1)

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- From a true normalized positive quadratic part, construct a common C¹ radial root.
The statement covers the annulus [1,2]; full sublevel identification is proved separately. -/
theorem exists_radialRoot_near_unitSphere {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0)
    (hH : ∀ y : E, fderiv ℝ (fderiv ℝ f) 0 y y = ‖y‖ ^ 2) :
    ∃ U : Set (ℝ × E), IsOpen U ∧ ({0} ×ˢ sphere (0 : E) 1) ⊆ U ∧
      ∃ ρ : (ℝ × E) → ℝ, ContDiffOn ℝ 1 ρ U ∧
        (∀ p ∈ U, ρ p ∈ Ioo (1 : ℝ) 2 ∧
          quadraticTaylorKernel f p.1 (ρ p • p.2) = 1) ∧
        ∀ p ∈ U, ∀ r ∈ Icc (1 : ℝ) 2,
          (quadraticTaylorKernel f p.1 (r • p.2) = 1 ↔ r = ρ p) ∧
          (quadraticTaylorKernel f p.1 (r • p.2) ≤ 1 ↔ r ≤ ρ p) ∧
          (quadraticTaylorKernel f p.1 (r • p.2) < 1 ↔ r < ρ p) := by
  have hn {θ : E} (hθ : θ ∈ sphere (0 : E) 1) : ‖θ‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hθ
  obtain ⟨U, hU, hKU, ρ, hρ, he, hi⟩ :=
    exists_contDiffOn_root_near_compact
      ((isCompact_singleton (x := (0 : ℝ))).prod (isCompact_sphere (0 : E) 1))
      (F := radialLevel f) (a := 1) (b := 2) (by norm_num)
      (by
        rintro ⟨s, θ⟩ ⟨hs, hθ⟩ r hr
        rcases hs with rfl
        exact contDiffAt_radialLevel_zero hf θ r)
      (by
        rintro ⟨s, θ⟩ ⟨hs, hθ⟩ r hr
        rcases hs with rfl
        rw [radialLevel_fderiv_radius_zero hf, hH, hn hθ]
        norm_num
        linarith [hr.1])
      (by
        rintro ⟨s, θ⟩ ⟨hs, hθ⟩
        rcases hs with rfl
        change 0 < 1 - quadraticTaylorKernel f 0 ((1 : ℝ) • θ)
        rw [quadraticTaylorKernel_zero_smul, hH, hn hθ]
        norm_num)
      (by
        rintro ⟨s, θ⟩ ⟨hs, hθ⟩
        rcases hs with rfl
        change 1 - quadraticTaylorKernel f 0 ((2 : ℝ) • θ) < 0
        rw [quadraticTaylorKernel_zero_smul, hH, hn hθ]
        norm_num)
  refine ⟨U, hU, hKU, ρ, hρ, ?_, ?_⟩
  · intro p hp
    refine ⟨(he p hp).1, ?_⟩
    have hh := (he p hp).2
    dsimp [radialLevel] at hh
    linarith
  · intro p hp r hr
    simpa only [radialLevel, sub_eq_zero, eq_comm (a := (1 : ℝ)), sub_nonneg, sub_pos] using
      hi p hp r hr

end YAND
