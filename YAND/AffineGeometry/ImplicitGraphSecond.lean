import YAND.AffineGeometry.ImplicitGraph
open Filter
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative of the genuine implicit graph at a normal-aligned point. -/
theorem normalAligned_implicitGraph_secondFDeriv
    {f : E × ℝ → ℝ} {ψ : E → ℝ} {z : E × ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ E ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0)
    (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) (u v : E) :
    fderiv ℝ (fderiv ℝ ψ) z.1 u v =
      -fderiv ℝ (fderiv ℝ f) z (u, 0) (v, 0) / q := by
  let φ : E → E × ℝ := fun x => (x, ψ x)
  have hφz : φ z.1 = z := Prod.ext rfl hz
  have hφ : ContDiffAt ℝ 2 φ z.1 := contDiffAt_id.prodMk hψ
  have hfc : ContDiffAt ℝ 2 f (φ z.1) := by rwa [hφz]
  have hg : (f ∘ φ) =ᶠ[𝓝 z.1] (fun _ => f z) := he
  have hzero : fderiv ℝ (fderiv ℝ (f ∘ φ)) z.1 = 0 := by
    rw [(hg.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp
  have hfirst : fderiv ℝ φ z.1 = graphTangent 0 := by
    rw [show φ = (fun x => (x, ψ x)) from rfl,
      (hasFDerivAt_graph (hψ.differentiableAt (by norm_num)).hasFDerivAt).fderiv, hDψ]
  have hc := secondFDeriv_fun_comp hfc hφ u v
  rw [hzero, hfirst, hφz, hD] at hc
  change (0 : ℝ) = fderiv ℝ (fderiv ℝ f) z (u, 0) (v, 0) +
    q * (fderiv ℝ (fderiv ℝ φ) z.1 u v).2 at hc
  rw [secondFDeriv_graph hψ] at hc
  apply (eq_div_iff hq).2
  change fderiv ℝ (fderiv ℝ ψ) z.1 u v * q = _
  dsimp only at hc
  linarith

end YAND
