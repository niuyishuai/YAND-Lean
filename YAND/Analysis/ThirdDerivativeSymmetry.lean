import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.NormNum

noncomputable section
open Filter
open scoped Topology ContDiff
namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first two derivative slots commute for the actual C³ third derivative. -/
theorem thirdFDeriv_swap_first {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact congrArg (fun L : E →L[ℝ] F => L w) ((h1.isSymmSndFDerivAt (by norm_num)).eq u v)

/-- The final two slots commute by differentiating the true local Hessian symmetry. -/
theorem thirdFDeriv_swap_last {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := h1.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have hd := (h2.differentiableAt (by norm_num)).hasFDerivAt
  have hL := (hd.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hR := (hd.clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const v x)
  have hh := congrArg (fun L : E →L[ℝ] F => L u)
    (hL.fderiv.symm.trans (he.fderiv_eq.trans hR.fderiv))
  simpa only [ContinuousLinearMap.comp_zero, zero_add, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using hh

end YAND
