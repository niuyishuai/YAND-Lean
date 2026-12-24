import YAND
open Set Module
open scoped ContDiff InnerProductSpace
namespace SublevelValidation
set_option maxSynthPendingDepth 10

theorem actualStrongHessian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (mu : ℝ) (L : NNReal)
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f)
    (hL : LipschitzWith L (gradient f)) (x u : E) :
    mu * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L :=
  ⟨YAND.strongConvex_hessian_lower (fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)) hc x u,
    YAND.smooth_hessian_norm_le (hf.contDiffAt.of_le (by norm_num)) hL⟩

theorem compactSublevel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (mu : ℝ)
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f) (hm : 0 < mu) (x0 : E) :
    IsCompact {x | f x ≤ f x0} :=
  YAND.strongConvex_sublevel_isCompact (fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)) hc hm x0

theorem uniformActualDirection (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (mu : ℝ) (L : NNReal) (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f) (hm : 0 < mu)
    (hL : LipschitzWith L (gradient f)) (x0 : E) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x, f x ≤ f x0 → ∀ hg : gradient f x ≠ 0,
      ‖YAND.analyticAffineDirection f x (gradient f x) hdim hg + ‖gradient f x‖⁻¹ • gradient f x‖ ≤ T ∧
      ‖YAND.analyticAffineDirection f x (gradient f x) hdim hg‖ ^ 2 ≤ 1 + T ^ 2 :=
  YAND.exists_sublevel_tangent_bound hdim hf hc hm hL x0

theorem actualInverseLower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f : E → ℝ) (mu : ℝ) (L : NNReal)
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f) (hm : 0 < mu)
    (hL : LipschitzWith L (gradient f)) (x : E) :
    0 < (L : ℝ) ∧ ‖gradient f x‖ ^ 2 / L ≤
      ⟪gradient f x, (YAND.hessianOperator f x).inverse (gradient f x)⟫_ℝ := by
  have hf2 : ∀ y, ContDiffAt ℝ 2 f y := fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)
  have hL0 := hm.trans_le (YAND.strongConvex_smooth_constants hf2 hc hL)
  exact ⟨hL0, YAND.strongConvex_newton_decrement_lower hf2 hc hm hL hL0 x⟩

end SublevelValidation
#print axioms SublevelValidation.actualStrongHessian
#print axioms SublevelValidation.compactSublevel
#print axioms SublevelValidation.uniformActualDirection
#print axioms SublevelValidation.actualInverseLower
