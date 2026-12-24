import Mathlib.Analysis.Calculus.ImplicitContDiff
import YAND.AffineGeometry.GraphDifferential
import YAND.AffineGeometry.SecondDerivativeChain

open Filter
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A normal-aligned nonzero differential yields an actual local level-set graph of the same class. -/
theorem exists_normalAligned_implicitGraph
    {f : E × ℝ → ℝ} {z : E × ℝ} {n : ℕ∞ω} {q : ℝ}
    (hf : ContDiffAt ℝ n f z) (hn : n ≠ 0) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ E ℝ) :
    ∃ ψ : E → ℝ, ψ z.1 = z.2 ∧ ContDiffAt ℝ n ψ z.1 ∧ fderiv ℝ ψ z.1 = 0 ∧
      (∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) ∧
      ∀ᶠ y in 𝓝 z, f y = f z ↔ ψ y.1 = y.2 := by
  have hi : ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 q hq)
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    simp [e, hD, ContinuousLinearEquiv.smulLeft]
  let ψ := hf.implicitFunction hn hi
  refine ⟨ψ, hf.implicitFunction_apply_self hn hi, hf.contDiffAt_implicitFunction hn hi, ?_,
    hf.eventually_apply_implicitFunction hn hi, hf.eventually_apply_eq_iff_implicitFunction hn hi⟩
  have h := (hf.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt.fderiv
  have hzero : (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    simp [hD]
  simpa only [ψ, hzero, ContinuousLinearMap.comp_zero, neg_zero] using h

omit [CompleteSpace E] in
/-- The graph's actual second derivative has zero tangential component. -/
theorem secondFDeriv_graph {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => (y, ψ y))) x u v =
      (0, fderiv ℝ (fderiv ℝ ψ) x u v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y => (y, ψ y))) x :=
    ((contDiffAt_id.prodMk hψ).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun y => fderiv ℝ (fun z => (z, ψ z)) y v) =ᶠ[𝓝 x]
      (fun y => graphTangent (fderiv ℝ ψ y) v) := by
    filter_upwards [hψ.eventually (by norm_num)] with y hy
    rw [(hasFDerivAt_graph (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
  have hev := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hd (differentiableAt_const v)] at hev
  have h := congrArg (fun L : E →L[ℝ] E × ℝ => L u) hev
  simpa only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply, fderiv_graphTangent_field hp] using h

end YAND
