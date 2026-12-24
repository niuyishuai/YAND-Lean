import YAND.Paper.GeometryClaims
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND.Paper
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]

theorem normalizedFieldInCharts_iff {X ξ : M → ((ι ⊕ Unit) → ℝ)} :
    NormalizedFieldInCharts X ξ ↔ IsManifoldBlaschkeField X ξ := by
  simp only [NormalizedFieldInCharts, IsManifoldBlaschkeField,
    IsParametricBlaschkeFieldOn, parametricVolumeForms_eq_iff, Function.comp_apply]

theorem affine_normal_exists [Nonempty ι] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] :
    AffineNormalExistenceClaim ι M := by
  intro X hX hor hnd
  obtain ⟨ξ, hs, hg, hu⟩ := manifoldBlaschke_existsUnique hX hor hnd
  refine ⟨ξ, hs, normalizedFieldInCharts_iff.mpr hg, ?_, ?_⟩
  · intro ζ hζ
    exact hu ζ (normalizedFieldInCharts_iff.mp hζ)
  · intro p V hVopen hVconn hV
    have hp := (hg p).mono hV
    have hXC : ContDiffOn ℝ 2 (X ∘ (chartAt (ι → ℝ) p).symm) V :=
      (contMDiffOn_iff_contDiffOn.mp (hX.comp_contMDiffOn
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ι → ℝ)) (x := p)))).mono hV |>.of_le (by simp)
    refine ⟨hp.unoriented, hp.unoriented.neg, ?_, ?_⟩
    · intro ζ hζ
      exact unorientedBlaschke_eq_or_neg hζ hp hVopen hVconn hXC
    · intro hne he
      obtain ⟨x, hx⟩ := hne
      exact hp.ne_neg_at hx (he hx)

theorem affine_data_covariance [Nonempty ι] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] :
    AffineDataCovarianceClaim ι M := by
  intro X ξ hX hξ A b hA
  have hg := normalizedFieldInCharts_iff.mp hξ
  refine ⟨normalizedFieldInCharts_iff.mpr (hg.ambientAffine A b hA), ?_⟩
  intro ζ hζ
  have he := manifoldBlaschke_ambientAffine_unique (hX.of_le (by simp)) hg A b hA
    (normalizedFieldInCharts_iff.mp hζ)
  refine ⟨he, ?_⟩
  intro p x _ t ht s hs
  have hsv : s.vector = A t.vector := hs.trans ((congrFun he _).trans (congrArg A ht.symm))
  exact ⟨fundamentalFormAt_ambientAffine t A b s hsv,
    inducedConnectionAt_ambientAffine t A b s hsv⟩

end YAND.Paper
