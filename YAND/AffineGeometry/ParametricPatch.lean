import YAND.AffineGeometry.ParametricProjection
import YAND.AffineGeometry.ParametricNormal

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual geometric Blaschke conditions on a parametrized patch. -/
def IsParametricBlaschkeFieldOn
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
    (η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ η x ∧ ∃ s : AffineTransversal (fderiv ℝ X x),
    s.vector = η x ∧ 0 < (transversalFrameMatrix (fderiv ℝ X x) s.vector).det ∧
    (transversalFrameMatrix (fderiv ℝ X x) s.vector).det =
      Real.sqrt |(parametricFundamentalMatrix s).det| ∧
    ∀ u, transversalConnectionAt s η u = 0

theorem parametricAffineNormal_isBlaschkeFieldOn
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 4 X U) (hξsmooth : ContDiffOn ℝ 2 ξ U)
    (t : ∀ x ∈ U, AffineTransversal (fderiv ℝ X x))
    (hξ : ∀ x hx, (t x hx).vector = ξ x)
    (hH : ∀ x hx, IsUnit (parametricFundamentalMatrix (t x hx)).det)
    (hθ : ∀ x hx, 0 < (transversalFrameMatrix (fderiv ℝ X x) (t x hx).vector).det) :
    IsParametricBlaschkeFieldOn X U (parametricAffineNormal X ξ) := by
  intro x hx
  have ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det := by
    rw [← hξ x hx]; exact transversalFrameMatrix_det_isUnit _ (t x hx)
  have hh : IsUnit (parametricFundamentalField X ξ x).det := by
    rw [parametricFundamentalField_eq (t x hx) (hξ x hx)]; exact hH x hx
  have hXx := hX.contDiffAt (hU.mem_nhds hx)
  have hξx := hξsmooth.contDiffAt (hU.mem_nhds hx)
  obtain ⟨hp, hv⟩ := parametricNormalTransversal_volume (t x hx) ξ (hH x hx) (hθ x hx)
  exact ⟨(parametricAffineNormal_contDiffAt 1 hXx hξx ht hh).differentiableAt (by norm_num),
    parametricNormalTransversal (t x hx) ξ (hH x hx) (hθ x hx),
    parametricNormalTransversal_vector (t x hx) (hξ x hx) (hH x hx) (hθ x hx),
    hp, hv, parametricAffineNormal_transversalConnection_zero (t x hx) (hξ x hx) hXx hξx (hH x hx) (hθ x hx)⟩

theorem IsParametricBlaschkeFieldOn.eqOn_parametricAffineNormal
    {X ξ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) (hU : IsOpen U)
    (hX : ContDiffOn ℝ 2 X U) (hξdiff : DifferentiableOn ℝ ξ U)
    (t : ∀ x ∈ U, AffineTransversal (fderiv ℝ X x))
    (hξ : ∀ x hx, (t x hx).vector = ξ x)
    (hH : ∀ x hx, IsUnit (parametricFundamentalMatrix (t x hx)).det)
    (hθ : ∀ x hx, 0 < (transversalFrameMatrix (fderiv ℝ X x) (t x hx).vector).det) :
    Set.EqOn η (parametricAffineNormal X ξ) U := by
  let a : (ι → ℝ) → ℝ := fun y => parametricConormal X ξ y (η y)
  let Z : (ι → ℝ) → (ι → ℝ) := fun y => parametricTangentProjection X ξ y (η y)
  have hscale : Set.EqOn a (parametricScaleField X ξ) U := by
    intro y hy
    obtain ⟨_, s, hs, hp, hv, _⟩ := hη y hy
    change parametricConormal X ξ y (η y) = _
    rw [parametricConormal_eq (t y hy) (hξ y hy), ← hs]
    unfold parametricScaleField
    rw [parametricFundamentalField_eq (t y hy) (hξ y hy), ← hξ y hy]
    exact normalizedTransversal_conormal_eq (t y hy) s (hH y hy) (hθ y hy) hp hv
  have hdecomp : Set.EqOn η (fun y => a y • ξ y + fderiv ℝ X y (Z y)) U := by
    intro y hy
    change η y = parametricConormal X ξ y (η y) • ξ y +
      fderiv ℝ X y (parametricTangentProjection X ξ y (η y))
    rw [parametricConormal_eq (t y hy) (hξ y hy),
      parametricTangentProjection_eq (t y hy) (hξ y hy), ← hξ y hy]
    exact ((t y hy).decomposition (η y)).symm.trans (add_comm _ _)
  intro x hx
  obtain ⟨hdη, s, hs, hp, hv, hτ⟩ := hη x hx
  have hXx := hX.contDiffAt (hU.mem_nhds hx)
  have hξx := hξdiff.differentiableAt (hU.mem_nhds hx)
  have ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det := by
    rw [← hξ x hx]; exact transversalFrameMatrix_det_isUnit _ (t x hx)
  have hcoeff := parametricCoefficientField_differentiableAt hXx hξx hdη ht
  have ha : DifferentiableAt ℝ a x := differentiableAt_pi.1 hcoeff (Sum.inr ())
  have hz : DifferentiableAt ℝ Z x :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.1 hcoeff (Sum.inl i)
  have hap : 0 < a x := by
    rw [hscale hx]
    apply affineTransversalScale_pos
    · rw [parametricFundamentalField_eq (t x hx) (hξ x hx)]; exact hH x hx
    · rw [← hξ x hx]; exact hθ x hx
  have hdscale := (hscale.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  have hddecomp := (hdecomp.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  have hZeq : Z x = parametricCorrectionField X ξ x := by
    rw [parametricCorrectionField_eq (t x hx) (hξ x hx)]
    apply fundamentalCorrection_unique (t x hx) (hH x hx)
    intro u
    have hc := transversalConnectionAt_change (t x hx) s hXx ha hξx hz hap.ne'
      (hξ x hx) (hs.trans (hdecomp hx)) u
    change s.conormal (fderiv ℝ (fun y => a y • ξ y + fderiv ℝ X y (Z y)) x u) = _ at hc
    rw [← hddecomp] at hc
    change transversalConnectionAt s η u = _ at hc
    rw [hτ u] at hc
    have hn := (div_eq_zero_iff).1 hc.symm
    have hn0 := hn.resolve_right hap.ne'
    rw [hdscale, hscale hx] at hn0
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linarith
  rw [hdecomp hx]
  change a x • ξ x + fderiv ℝ X x (Z x) = _
  rw [hscale hx, hZeq]
  rfl

theorem parametricBlaschkeField_existsUniqueOn
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 4 X U) (hξsmooth : ContDiffOn ℝ 2 ξ U)
    (t : ∀ x ∈ U, AffineTransversal (fderiv ℝ X x))
    (hξ : ∀ x hx, (t x hx).vector = ξ x)
    (hH : ∀ x hx, IsUnit (parametricFundamentalMatrix (t x hx)).det)
    (hθ : ∀ x hx, 0 < (transversalFrameMatrix (fderiv ℝ X x) (t x hx).vector).det) :
    ∃ η, IsParametricBlaschkeFieldOn X U η ∧
      ∀ ζ, IsParametricBlaschkeFieldOn X U ζ → Set.EqOn ζ η U := by
  refine ⟨parametricAffineNormal X ξ,
    parametricAffineNormal_isBlaschkeFieldOn hU hX hξsmooth t hξ hH hθ, ?_⟩
  intro ζ hζ
  exact hζ.eqOn_parametricAffineNormal hU (hX.of_le (by norm_num))
    (hξsmooth.differentiableOn (by norm_num)) t hξ hH hθ

/-- The normalized field on a fixed parametrization is independent of its compatible initial field. -/
theorem parametricAffineNormal_initialField_independent
    {X ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 4 X U)
    (hξsmooth : ContDiffOn ℝ 2 ξ U) (hζsmooth : ContDiffOn ℝ 2 ζ U)
    (t s : ∀ x ∈ U, AffineTransversal (fderiv ℝ X x))
    (hξ : ∀ x hx, (t x hx).vector = ξ x) (hζ : ∀ x hx, (s x hx).vector = ζ x)
    (htH : ∀ x hx, IsUnit (parametricFundamentalMatrix (t x hx)).det)
    (hsH : ∀ x hx, IsUnit (parametricFundamentalMatrix (s x hx)).det)
    (htθ : ∀ x hx, 0 < (transversalFrameMatrix (fderiv ℝ X x) (t x hx).vector).det)
    (hsθ : ∀ x hx, 0 < (transversalFrameMatrix (fderiv ℝ X x) (s x hx).vector).det) :
    Set.EqOn (parametricAffineNormal X ξ) (parametricAffineNormal X ζ) U :=
  (parametricAffineNormal_isBlaschkeFieldOn hU hX hξsmooth t hξ htH htθ).eqOn_parametricAffineNormal
    hU (hX.of_le (by norm_num)) (hζsmooth.differentiableOn (by norm_num)) s hζ hsH hsθ

end YAND
