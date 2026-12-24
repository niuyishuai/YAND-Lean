import YAND.Analysis.QuadraticTaylorDerivative
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual two-parameter radial rescaling of the level graph. -/
noncomputable def quadraticRadius (f : E → ℝ) (θ : E) (p : ℝ × ℝ) : ℝ :=
  quadraticTaylorKernel f p.1 (p.2 • θ)

theorem contDiffAt_quadraticRadius_zero {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (θ : E) (r : ℝ) :
    ContDiffAt ℝ 1 (quadraticRadius f θ) (0, r) := by
  have hp : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1, p.2 • θ)) (0, r) := by fun_prop
  exact (contDiffAt_quadraticTaylorKernel_zero hf (r • θ)).comp ((0 : ℝ), r) hp

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both partial derivatives are derivatives of the actual rescaled function. -/
theorem quadraticRadius_fderiv_zero {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (θ : E) (r a b : ℝ) :
    fderiv ℝ (quadraticRadius f θ) (0, r) (a, b) =
      a * ((1 / 6 : ℝ) * r ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) +
      b * (r * fderiv ℝ (fderiv ℝ f) 0 θ θ) := by
  have hF := ((contDiffAt_quadraticRadius_zero hf θ r).differentiableAt (by norm_num)).hasFDerivAt
  have hleft : HasDerivAt (fun s : ℝ => quadraticTaylorKernel f s (r • θ))
      (fderiv ℝ (quadraticRadius f θ) (0, r) (1, 0)) 0 := by
    exact hF.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 r)) rfl
  have hright : HasDerivAt (fun s : ℝ => quadraticTaylorKernel f 0 (s • θ))
      (fderiv ℝ (quadraticRadius f θ) (0, r) (0, 1)) r := by
    exact hF.comp_hasDerivAt_of_eq r
      ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r)) rfl
  have hA := hleft.unique (quadraticTaylorKernel_hasDerivAt_scale_zero hf (r • θ))
  have hB := hright.unique (quadraticTaylorKernel_hasDerivAt_radius_zero f r θ)
  rw [show (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by
    ext <;> simp, map_add, map_smul, map_smul, hA, hB]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once a genuine differentiable radial root has been constructed, its first derivative is forced.
This auxiliary statement does not assert existence of that root. -/
theorem quadraticRadius_root_derivative {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (θ : E)
    (hH : fderiv ℝ (fderiv ℝ f) 0 θ θ = 1)
    {r : ℝ → ℝ} {r' : ℝ} (hr : HasDerivAt r r' 0)
    (hR : 0 < r 0) (hR2 : (r 0) ^ 2 = 2)
    (hroot : (fun s : ℝ => quadraticTaylorKernel f s (r s • θ)) =ᶠ[𝓝 0] fun _ => 1) :
    r' = -(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3 := by
  have hF := ((contDiffAt_quadraticRadius_zero hf θ (r 0)).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => quadraticTaylorKernel f s (r s • θ))
      (fderiv ℝ (quadraticRadius f θ) (0, r 0) (1, r')) 0 :=
    hF.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).prodMk hr) rfl
  have hz : fderiv ℝ (quadraticRadius f θ) (0, r 0) (1, r') = 0 :=
    (hc.congr_of_eventuallyEq hroot.symm).unique (hasDerivAt_const 0 (1 : ℝ))
  rw [quadraticRadius_fderiv_zero hf, hH] at hz
  have hcube : (r 0) ^ 3 = 2 * r 0 := by nlinarith [hR2]
  rw [hcube] at hz
  have he : r 0 * (r' + fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ / 3) = 0 := by
    nlinarith [hz]
  have := (mul_eq_zero.mp he).resolve_left hR.ne'
  linarith

end YAND
