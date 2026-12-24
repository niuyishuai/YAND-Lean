import YAND.AffineGeometry.ImplicitGraphSecond
import YAND.AffineGeometry.ThirdDerivativeChain
open Filter
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem thirdFDeriv_graph {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 3 ψ x) (w u v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => (y, ψ y)))) x w u v =
      (0, fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x w u v) := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) x := h1.fderiv_right (by norm_num)
  have hg1 : ContDiffAt ℝ 2 (fderiv ℝ (fun y => (y, ψ y))) x :=
    (contDiffAt_id.prodMk hψ).fderiv_right (by norm_num)
  have hg2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => (y, ψ y)))) x :=
    hg1.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (fun z => (z, ψ z))) y u v) =ᶠ[𝓝 x]
      (fun y => (0, fderiv ℝ (fderiv ℝ ψ) y u v)) := by
    filter_upwards [hψ.eventually (by norm_num)] with y hy
    exact secondFDeriv_graph (hy.of_le (by norm_num)) u v
  have hL := ((hg2.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have hR := (hasFDerivAt_const (0 : E) x).prodMk
    (((h2.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x))
  have hh := congrArg (fun L : E →L[ℝ] E × ℝ => L w) (hL.fderiv.symm.trans (he.fderiv_eq.trans hR.fderiv))
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.prod_apply,
    _root_.zero_apply, ContinuousLinearMap.flip_apply] using hh

/-- The complete third-order implicit formula; all mixed normal-Hessian terms are retained. -/
theorem normalAligned_implicitGraph_thirdFDeriv
    {f : E × ℝ → ℝ} {ψ : E → ℝ} {z : E × ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 3 f z) (hψ : ContDiffAt ℝ 3 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ E ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0)
    (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) (w u v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z.1 w u v =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (w, 0) (u, 0) (v, 0) / q +
      (fderiv ℝ (fderiv ℝ f) z (w, 0) (u, 0) * fderiv ℝ (fderiv ℝ f) z (v, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ f) z (w, 0) (v, 0) * fderiv ℝ (fderiv ℝ f) z (u, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ f) z (u, 0) (v, 0) * fderiv ℝ (fderiv ℝ f) z (w, 0) (0, 1)) / q ^ 2 := by
  let φ : E → E × ℝ := fun x => (x, ψ x)
  have hφz : φ z.1 = z := Prod.ext rfl hz
  have hφ : ContDiffAt ℝ 3 φ z.1 := contDiffAt_id.prodMk hψ
  have hfc : ContDiffAt ℝ 3 f (φ z.1) := by rwa [hφz]
  have hg : (f ∘ φ) =ᶠ[𝓝 z.1] (fun _ => f z) := he
  have hzero : fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ φ))) z.1 = 0 := by
    rw [((hg.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv_eq]
    simp
  have hfirst : fderiv ℝ φ z.1 = graphTangent 0 := by
    rw [show φ = (fun x => (x, ψ x)) from rfl,
      (hasFDerivAt_graph (hψ.differentiableAt (by norm_num)).hasFDerivAt).fderiv, hDψ]
  have hsec := normalAligned_implicitGraph_secondFDeriv (hf.of_le (by norm_num))
    (hψ.of_le (by norm_num)) hz hq hD hDψ he
  have hc := thirdFDeriv_fun_comp hfc hφ w u v
  rw [hzero, hfirst, hφz, hD] at hc
  change (0 : ℝ) =
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (w, 0) (u, 0) (v, 0) +
    fderiv ℝ (fderiv ℝ f) z (fderiv ℝ (fderiv ℝ φ) z.1 w u) (v, 0) +
    fderiv ℝ (fderiv ℝ f) z (u, 0) (fderiv ℝ (fderiv ℝ φ) z.1 w v) +
    fderiv ℝ (fderiv ℝ f) z (w, 0) (fderiv ℝ (fderiv ℝ φ) z.1 u v) +
    q * (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z.1 w u v).2 at hc
  rw [secondFDeriv_graph (hψ.of_le (by norm_num)), secondFDeriv_graph (hψ.of_le (by norm_num)),
    secondFDeriv_graph (hψ.of_le (by norm_num)), thirdFDeriv_graph hψ] at hc
  have hv (a : ℝ) : ((0, a) : E × ℝ) = a • (0, 1) := by simp
  rw [hv (fderiv ℝ (fderiv ℝ ψ) z.1 w u), hv (fderiv ℝ (fderiv ℝ ψ) z.1 w v),
    hv (fderiv ℝ (fderiv ℝ ψ) z.1 u v)] at hc
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hc
  rw [(hf.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (v, 0)] at hc
  simp only [hsec] at hc
  field_simp
  field_simp at hc
  nlinarith

end YAND
