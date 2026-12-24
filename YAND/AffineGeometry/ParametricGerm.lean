import YAND.AffineGeometry.ReparametrizationField
import YAND.AffineGeometry.ParametricGluing

open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def AffineTransversal.congrLinear {L M : E →L[ℝ] F}
    (t : AffineTransversal L) (he : L = M) : AffineTransversal M where
  vector := t.vector
  bijective := by rw [← he]; exact t.bijective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem parametricFundamentalMatrix_congr_of_eventuallyEq
    {X Y : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (he : X =ᶠ[𝓝 x] Y)
    (t : AffineTransversal (fderiv ℝ X x)) (s : AffineTransversal (fderiv ℝ Y x))
    (hs : s.vector = t.vector) :
    parametricFundamentalMatrix s = parametricFundamentalMatrix t := by
  have hM : fderiv ℝ Y x = (fderiv ℝ X x).comp (ContinuousLinearEquiv.refl ℝ (ι → ℝ)).toContinuousLinearMap := by
    simpa using (he.fderiv_eq (𝕜 := ℝ)).symm
  have hc := t.conormal_reparametrize s (ContinuousLinearEquiv.refl ℝ (ι → ℝ)) hM hs
  have hD := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  ext i j
  change s.conormal (fderiv ℝ (fderiv ℝ Y) x (Pi.single i 1) (Pi.single j 1)) =
    t.conormal (fderiv ℝ (fderiv ℝ X) x (Pi.single i 1) (Pi.single j 1))
  rw [hc, hD]

theorem IsParametricBlaschkeFieldOn.congr_parametrization
    {X Y η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) (hU : IsOpen U) (he : Set.EqOn X Y U) :
    IsParametricBlaschkeFieldOn Y U η := by
  intro x hx
  have hg := he.eventuallyEq_of_mem (hU.mem_nhds hx)
  have hD := hg.fderiv_eq (𝕜 := ℝ)
  obtain ⟨hd, t, ht, hp, hv, hτ⟩ := hη x hx
  let s := t.congrLinear hD
  have hs : s.vector = t.vector := rfl
  have hf : transversalFrameMatrix (fderiv ℝ Y x) s.vector =
      transversalFrameMatrix (fderiv ℝ X x) t.vector := by rw [hs, ht, hD]
  refine ⟨hd, s, ht, ?_, ?_, ?_⟩
  · rwa [hf]
  · rw [hf, parametricFundamentalMatrix_congr_of_eventuallyEq hg t s hs]
    exact hv
  · intro u
    have hM : fderiv ℝ Y x = (fderiv ℝ X x).comp (ContinuousLinearEquiv.refl ℝ (ι → ℝ)).toContinuousLinearMap := by
      simpa using hD.symm
    change s.conormal (fderiv ℝ η x u) = 0
    rw [t.conormal_reparametrize s (ContinuousLinearEquiv.refl ℝ (ι → ℝ)) hM hs]
    exact hτ u

/-- Independent local fields agree when their immersion maps agree only on the coordinate overlap. -/
theorem blaschkeField_coordinateOverlap
    {X Y η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)}
    {U V : Set (ι → ℝ)} (hη : IsParametricBlaschkeFieldOn X U η)
    (hU : IsOpen U) (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ V)
    (hmaps : Set.MapsTo φ V U) (hXY : Set.EqOn (X ∘ φ) Y V)
    (J : ∀ x ∈ V, (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (hJ : ∀ x hx, fderiv ℝ φ x = (J x hx).toContinuousLinearMap)
    (hJpos : ∀ x hx, 0 < (LinearMap.toMatrix' (J x hx).toLinearMap).det)
    (hζ : IsParametricBlaschkeFieldOn Y V ζ) : Set.EqOn ζ (η ∘ φ) V := by
  have hp := (hη.reparametrize hU hV hX hφ hmaps J hJ hJpos).congr_parametrization hV hXY
  exact hζ.unique hp hV ((hX.comp hφ hmaps).congr hXY.symm)

end YAND
