import YAND.AffineGeometry.LocalTransversal
import YAND.AffineGeometry.ParametricPatch

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pointwise nondegenerate transversal suffices for local smooth existence and geometric uniqueness. -/
theorem parametricBlaschke_local_existsUnique
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)} {x : ι → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det) :
    ∃ V : Set (ι → ℝ), V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧
      ∃ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ), ContDiffOn ℝ ∞ η V ∧
        IsParametricBlaschkeFieldOn X V η ∧
        ∀ ζ, IsParametricBlaschkeFieldOn X V ζ → Set.EqOn ζ η V := by
  let t0 := unitVolumeTransversal t
  have ht0 : 0 < (transversalFrameMatrix (fderiv ℝ X x) t0.vector).det := by
    rw [unitVolumeTransversal_det]; norm_num
  have hH0 := unitVolumeTransversal_nondegenerate t hH
  obtain ⟨W, hWo, hxW, hW⟩ := exists_constant_transversal_patch
    ((hX.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) t0 ht0 hH0
  let V := W ∩ U
  have hVo : IsOpen V := hWo.inter hU
  have hVU : V ⊆ U := Set.inter_subset_right
  let ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ) := fun _ => t0.vector
  let frames : ∀ y ∈ V, AffineTransversal (fderiv ℝ X y) := fun y hy =>
    AffineTransversal.ofFrameDet (fderiv ℝ X y) t0.vector
      (isUnit_iff_ne_zero.mpr (hW y hy.1).1.ne')
  have hξ : ∀ y hy, (frames y hy).vector = ξ y := fun _ _ => rfl
  have hh : ∀ y hy, IsUnit (parametricFundamentalMatrix (frames y hy)).det := by
    intro y hy
    rw [← parametricFundamentalField_eq (frames y hy) (hξ y hy)]
    exact (hW y hy.1).2
  have hp : ∀ y hy, 0 < (transversalFrameMatrix (fderiv ℝ X y) (frames y hy).vector).det :=
    fun y hy => (hW y hy.1).1
  have hXV : ContDiffOn ℝ 4 X V := (hX.mono hVU).of_le (by simp)
  have hξV : ContDiffOn ℝ 2 ξ V := contDiffOn_const
  have hnormal := parametricAffineNormal_isBlaschkeFieldOn hVo hXV hξV frames hξ hh hp
  refine ⟨V, hVU, hVo, ⟨hxW, hx⟩, parametricAffineNormal X ξ, ?_, hnormal, ?_⟩
  · intro y hy
    have hht : IsUnit (transversalFrameMatrix (fderiv ℝ X y) (ξ y)).det :=
      isUnit_iff_ne_zero.mpr (hW y hy.1).1.ne'
    exact (parametricAffineNormal_smoothAt
      (hX.contDiffAt (hU.mem_nhds hy.2)) contDiffAt_const hht (hW y hy.1).2).contDiffWithinAt
  · intro ζ hζ
    exact hζ.eqOn_parametricAffineNormal hVo (hXV.of_le (by norm_num))
      (hξV.differentiableOn (by norm_num)) frames hξ hh hp

end YAND
