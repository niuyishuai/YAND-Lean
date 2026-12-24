import YAND.AffineGeometry.LocalBlaschke
import YAND.AffineGeometry.AmbientCovariance

open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem IsParametricBlaschkeFieldOn.mono
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U V : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) (hV : V ⊆ U) :
    IsParametricBlaschkeFieldOn X V η := fun x hx => hη x (hV hx)

theorem IsParametricBlaschkeFieldOn.congr
    {X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) (hU : IsOpen U) (he : Set.EqOn η ζ U) :
    IsParametricBlaschkeFieldOn X U ζ := by
  intro x hx
  have hg := he.eventuallyEq_of_mem (hU.mem_nhds hx)
  obtain ⟨hd, t, ht, hp, hv, hτ⟩ := hη x hx
  refine ⟨hd.congr_of_eventuallyEq hg.symm, t, ht.trans (he hx), hp, hv, ?_⟩
  intro u
  change t.conormal (fderiv ℝ ζ x u) = 0
  rw [← hg.fderiv_eq (𝕜 := ℝ)]
  exact hτ u

/-- Smooth existence on an entire open parameter domain, without a preselected initial field. -/
theorem parametricBlaschke_global_existsUniqueOn
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hnd : ∀ x ∈ U, ∃ t : AffineTransversal (fderiv ℝ X x),
      IsUnit (parametricFundamentalMatrix t).det) :
    ∃ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ), ContDiffOn ℝ ∞ η U ∧
      IsParametricBlaschkeFieldOn X U η ∧
      ∀ ζ, IsParametricBlaschkeFieldOn X U ζ → Set.EqOn ζ η U := by
  classical
  choose t ht using hnd
  choose V hVU hVo hxV η hηsmooth hηgeom hηuniq using
    fun x hx => parametricBlaschke_local_existsUnique hU hx hX (t x hx) (ht x hx)
  let ηglobal : (ι → ℝ) → ((ι ⊕ Unit) → ℝ) :=
    fun y => if hy : y ∈ U then η y hy y else 0
  have heq : ∀ x hx, Set.EqOn ηglobal (η x hx) (V x hx) := by
    intro x hx y hy
    have hyU := hVU x hx hy
    have ho : IsOpen (V y hyU ∩ V x hx) := (hVo y hyU).inter (hVo x hx)
    have hs : V y hyU ∩ V x hx ⊆ U := Set.inter_subset_left.trans (hVU y hyU)
    have hc := ((hηgeom y hyU).mono Set.inter_subset_left).unique
      ((hηgeom x hx).mono Set.inter_subset_right) ho ((hX.mono hs).of_le (by simp))
    change (if hy : y ∈ U then η y hy y else 0) = η x hx y
    rw [dite_eq_left hyU]
    exact hc ⟨hxV y hyU, hy⟩
  have hg : IsParametricBlaschkeFieldOn X U ηglobal := by
    intro x hx
    exact ((hηgeom x hx).congr (hVo x hx) (heq x hx).symm) x (hxV x hx)
  refine ⟨ηglobal, ?_, hg, ?_⟩
  · intro x hx
    have hc := (hηsmooth x hx).contDiffAt ((hVo x hx).mem_nhds (hxV x hx))
    exact (hc.congr_of_eventuallyEq
      ((heq x hx).eventuallyEq_of_mem ((hVo x hx).mem_nhds (hxV x hx)))).contDiffWithinAt
  · intro ζ hζ
    exact hζ.unique hg hU (hX.of_le (by simp))

end YAND
