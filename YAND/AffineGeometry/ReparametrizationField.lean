import YAND.AffineGeometry.ReparametrizationMetric
import YAND.AffineGeometry.AmbientCovariance

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def AffineTransversal.pullbackParametrization
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : DifferentiableAt ℝ X (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (t : AffineTransversal (fderiv ℝ X (φ x)))
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap) :
    AffineTransversal (fderiv ℝ (X ∘ φ) x) where
  vector := t.vector
  bijective := by
    rw [fderiv_comp x hX hφ, hJ]
    exact (t.reparametrize J).bijective

theorem IsParametricBlaschkeFieldOn.reparametrize
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)}
    {U V : Set (ι → ℝ)} (hη : IsParametricBlaschkeFieldOn X U η)
    (hU : IsOpen U) (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ V)
    (hmaps : Set.MapsTo φ V U)
    (J : ∀ x ∈ V, (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (hJ : ∀ x hx, fderiv ℝ φ x = (J x hx).toContinuousLinearMap)
    (hJpos : ∀ x hx, 0 < (LinearMap.toMatrix' (J x hx).toLinearMap).det) :
    IsParametricBlaschkeFieldOn (X ∘ φ) V (η ∘ φ) := by
  intro x hx
  have hXu := hX.contDiffAt (hU.mem_nhds (hmaps hx))
  have hφx := hφ.contDiffAt (hV.mem_nhds hx)
  have hXd := hXu.differentiableAt (by norm_num)
  have hφd := hφx.differentiableAt (by norm_num)
  obtain ⟨hdη, t, ht, hp, hv, hτ⟩ := hη (φ x) (hmaps hx)
  let s := t.pullbackParametrization hXd hφd (J x hx) (hJ x hx)
  have hs : s.vector = t.vector := rfl
  have hf : (transversalFrameMatrix (fderiv ℝ (X ∘ φ) x) s.vector).det =
      (LinearMap.toMatrix' (J x hx).toLinearMap).det *
        (transversalFrameMatrix (fderiv ℝ X (φ x)) t.vector).det := by
    rw [hs, fderiv_comp x hXd hφd, hJ x hx]
    exact transversalFrameMatrix_det_reparametrize _ _ _
  refine ⟨hdη.comp x hφd, s, ht, ?_, ?_, ?_⟩
  · rw [hf]
    exact mul_pos (hJpos x hx) hp
  · rw [hf, parametricMetricVolume_reparametrize hXu hφx (J x hx) (hJ x hx) t s hs,
      abs_of_pos (hJpos x hx), hv]
  · intro u
    rw [transversalConnectionAt_reparametrize hXd hφd hdη (J x hx) (hJ x hx) t s hs]
    exact hτ _

theorem blaschkeField_reparametrize_unique
    {X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)}
    {U V : Set (ι → ℝ)} (hη : IsParametricBlaschkeFieldOn X U η)
    (hU : IsOpen U) (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ V)
    (hmaps : Set.MapsTo φ V U)
    (J : ∀ x ∈ V, (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (hJ : ∀ x hx, fderiv ℝ φ x = (J x hx).toContinuousLinearMap)
    (hJpos : ∀ x hx, 0 < (LinearMap.toMatrix' (J x hx).toLinearMap).det)
    (hζ : IsParametricBlaschkeFieldOn (X ∘ φ) V ζ) : Set.EqOn ζ (η ∘ φ) V :=
  hζ.unique (hη.reparametrize hU hV hX hφ hmaps J hJ hJpos) hV (hX.comp hφ hmaps)

end YAND
