import YAND.AffineGeometry.SecondDerivativeChain

open Filter
open scoped Topology ContDiff
namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The full third chain rule on three independent tangent vectors. -/
theorem thirdFDeriv_fun_comp {f : F → G} {φ : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f (φ x)) (hφ : ContDiffAt ℝ 3 φ x) (w u v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ φ))) x w u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (φ x)
        (fderiv ℝ φ x w) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ (fderiv ℝ φ) x w u) (fderiv ℝ φ x v) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x u) (fderiv ℝ (fderiv ℝ φ) x w v) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x w) (fderiv ℝ (fderiv ℝ φ) x u v) +
      fderiv ℝ f (φ x) (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x w u v) := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) (φ x) := hf.fderiv_right (by norm_num)
  have hf2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) (φ x) := hf1.fderiv_right (by norm_num)
  have hφ1 : ContDiffAt ℝ 2 (fderiv ℝ φ) x := hφ.fderiv_right (by norm_num)
  have hφ2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) x := hφ1.fderiv_right (by norm_num)
  have hcomp : ContDiffAt ℝ 3 (f ∘ φ) x := hf.comp x hφ
  have hcomp1 : ContDiffAt ℝ 2 (fderiv ℝ (f ∘ φ)) x := hcomp.fderiv_right (by norm_num)
  have hcomp2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (f ∘ φ))) x := hcomp1.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (f ∘ φ)) y u v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) +
        fderiv ℝ f (φ y) (fderiv ℝ (fderiv ℝ φ) y u v)) := by
    filter_upwards [hφ.eventually (by norm_num),
      hφd.continuousAt.eventually (hf.eventually (by norm_num))] with y hφy hfy
    exact secondFDeriv_fun_comp (hfy.of_le (by norm_num)) (hφy.of_le (by norm_num)) u v
  have hL := ((hcomp2.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have hpu := (hφ1.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  have hpv := (hφ1.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hp2 := ((hφ2.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have hR1 := (((hf2.differentiableAt (by norm_num)).hasFDerivAt.comp x hφd.hasFDerivAt).clm_apply hpu).clm_apply hpv
  have hR2 := ((hf1.differentiableAt (by norm_num)).hasFDerivAt.comp x hφd.hasFDerivAt).clm_apply hp2
  have hR := hR1.add hR2
  simp only [Function.comp_def] at hR
  have hh := congrArg (fun L : E →L[ℝ] G => L w) (hL.fderiv.symm.trans (he.fderiv_eq.trans hR.fderiv))
  simpa only [ContinuousLinearMap.comp_zero, zero_add, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    add_assoc, add_comm, add_left_comm] using hh

end YAND
