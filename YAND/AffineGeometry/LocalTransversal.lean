import YAND.AffineGeometry.ParametricNormal

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An invertible actual column matrix gives precisely the transversal direct-sum condition. -/
noncomputable def AffineTransversal.ofFrameDet
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (h : IsUnit (transversalFrameMatrix L ξ).det) : AffineTransversal L where
  vector := ξ
  bijective := by
    have hact (q : (ι → ℝ) × ℝ) :
        transversalFrameMatrix L ξ *ᵥ Sum.elim q.1 (fun _ => q.2) = transversalMap L ξ q := by
      rw [transversalFrameMatrix_mulVec]
      rfl
    constructor
    · intro q r hqr
      have he := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h)
        ((hact q).trans (hqr.trans (hact r).symm))
      apply Prod.ext
      · funext i; exact congrFun he (Sum.inl i)
      · exact congrFun he (Sum.inr ())
    · intro w
      refine ⟨((fun i => ((transversalFrameMatrix L ξ)⁻¹ *ᵥ w) (Sum.inl i)),
        ((transversalFrameMatrix L ξ)⁻¹ *ᵥ w) (Sum.inr ())), ?_⟩
      change L (fun i => ((transversalFrameMatrix L ξ)⁻¹ *ᵥ w) (Sum.inl i)) +
        ((transversalFrameMatrix L ξ)⁻¹ *ᵥ w) (Sum.inr ()) • ξ = w
      rw [← transversalFrameMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h,
        Matrix.one_mulVec]

theorem exists_positive_transversal
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (hL : Function.Injective L) :
    ∃ t : AffineTransversal L, 0 < (transversalFrameMatrix L t.vector).det := by
  have hr : LinearMap.range L.toLinearMap ≠ ⊤ := by
    intro he
    have hh := LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL
    rw [he, finrank_top] at hh
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_unique] at hh
    omega
  obtain ⟨ξ, hξ⟩ := SetLike.exists_not_mem_of_ne_top (LinearMap.range L.toLinearMap) hr rfl
  let t := AffineTransversal.ofCodimensionOne L hL ξ hξ (by simp)
  by_cases hp : 0 < (transversalFrameMatrix L t.vector).det
  · exact ⟨t, hp⟩
  · refine ⟨t.change (-1) (by norm_num) 0, ?_⟩
    change 0 < (transversalFrameMatrix L ((-1) • t.vector + L 0)).det
    rw [transversalFrameMatrix_det_change]
    have hn := (transversalFrameMatrix_det_isUnit L t).ne_zero
    have hlt := lt_of_le_of_ne (le_of_not_gt hp) hn
    simpa using neg_pos.mpr hlt

/-- A pointwise positive nondegenerate frame remains such on an open patch with constant transversal. -/
theorem exists_constant_transversal_patch
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (t : AffineTransversal (fderiv ℝ X x))
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (hH : IsUnit (parametricFundamentalMatrix t).det) :
    ∃ V : Set (ι → ℝ), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      0 < (transversalFrameMatrix (fderiv ℝ X y) t.vector).det ∧
      IsUnit (parametricFundamentalField X (fun _ => t.vector) y).det := by
  have hL : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  have hf := (MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := 1)).contDiffAt.comp x
    (transversalFrameMatrix_contDiffAt 1 hL (contDiffAt_const (c := t.vector)))
  have hp : ∀ᶠ y in 𝓝 x, 0 < (transversalFrameMatrix (fderiv ℝ X y) t.vector).det :=
    hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hθ)
  have hm := parametricFundamentalField_contDiffAt 0 hX
    (contDiffAt_const (c := t.vector)) (transversalFrameMatrix_det_isUnit _ t)
  have hd := (MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := 0)).contDiffAt.comp x hm
  have hn : (parametricFundamentalField X (fun _ => t.vector) x).det ≠ 0 := by
    rw [parametricFundamentalField_eq t rfl]
    exact hH.ne_zero
  have he := hd.continuousAt.eventually_ne hn
  have hv : {y | 0 < (transversalFrameMatrix (fderiv ℝ X y) t.vector).det ∧
      IsUnit (parametricFundamentalField X (fun _ => t.vector) y).det} ∈ 𝓝 x := by
    filter_upwards [hp, he] with y hy hn
    exact ⟨hy, isUnit_iff_ne_zero.mpr hn⟩
  obtain ⟨V, hsub, hVo, hxV⟩ := mem_nhds_iff.1 hv
  exact ⟨V, hVo, hxV, fun y hy => hsub hy⟩

/-- Rescale an arbitrary transversal to unit initial volume; this is not Blaschke normalization. -/
noncomputable def unitVolumeTransversal
    {L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)} (t : AffineTransversal L) : AffineTransversal L :=
  t.change ((transversalFrameMatrix L t.vector).det)⁻¹
    (inv_ne_zero (transversalFrameMatrix_det_isUnit L t).ne_zero) 0

theorem unitVolumeTransversal_det
    {L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)} (t : AffineTransversal L) :
    (transversalFrameMatrix L (unitVolumeTransversal t).vector).det = 1 := by
  change (transversalFrameMatrix L (((transversalFrameMatrix L t.vector).det)⁻¹ • t.vector + L 0)).det = 1
  rw [transversalFrameMatrix_det_change,
    inv_mul_cancel₀ (transversalFrameMatrix_det_isUnit L t).ne_zero]

theorem unitVolumeTransversal_nondegenerate
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det) :
    IsUnit (parametricFundamentalMatrix (unitVolumeTransversal t)).det := by
  unfold unitVolumeTransversal
  rw [parametricFundamentalMatrix_change, Matrix.det_smul, inv_inv]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero _ (transversalFrameMatrix_det_isUnit _ t).ne_zero) hH.ne_zero)

end YAND
