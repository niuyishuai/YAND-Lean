import YAND.Analysis.CubicContraction
import YAND.Analysis.ThirdDerivativeSymmetry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Metric Module
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The full vector first moment of an arbitrary continuous cubic form. -/
theorem sphere_cubic_vector_contraction (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    (∫ θ : sphere (0 : E) 1, T θ θ θ • (θ : E) ∂(volume : Measure E).toSphere) =
      ((volume : Measure E).toSphere.real Set.univ /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) •
        ∑ i, ((∑ j, T (b i) (b j) (b j)) + (∑ j, T (b j) (b i) (b j)) +
          (∑ j, T (b j) (b j) (b i))) • b i := by
  classical
  have hI : Integrable (fun θ : sphere (0 : E) 1 => T θ θ θ • (θ : E))
      (volume : Measure E).toSphere :=
    (by fun_prop : Continuous (fun θ : sphere (0 : E) 1 => T θ θ θ • (θ : E))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply b.repr.injective
  ext i
  change b.repr _ i = b.repr _ i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  change ⟪b i, (∫ θ : sphere (0 : E) 1, T θ θ θ • (θ : E) ∂(volume : Measure E).toSphere)⟫_ℝ = _
  have hinner := (innerSL ℝ (b i)).integral_comp_comm hI
  simp only [innerSL_apply_apply] at hinner
  rw [← hinner]
  change (∫ θ : sphere (0 : E) 1, ⟪b i, T θ θ θ • (θ : E)⟫_ℝ
    ∂(volume : Measure E).toSphere) = _
  have heq (θ : sphere (0 : E) 1) :
      ⟪b i, T θ θ θ • (θ : E)⟫_ℝ = ⟪b i, (θ : E)⟫_ℝ * T θ θ θ := by
    rw [real_inner_smul_right, mul_comm]
  simp_rw [heq]
  rw [sphere_cubic_moment_basis b T i]
  simp [inner_sum, real_inner_smul_right, b.inner_eq_ite]

/-- For the actual C³ third derivative, the three contractions agree. -/
theorem sphere_thirdFDeriv_vector_contraction (b : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    (∫ θ : sphere (0 : E) 1, (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x θ θ θ) • (θ : E)
      ∂(volume : Measure E).toSphere) =
      (3 * ((volume : Measure E).toSphere.real Set.univ /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)))) •
        ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (b i) (b j) (b j)) • b i := by
  classical
  rw [sphere_cubic_vector_contraction b]
  have h2 (i j : ι) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (b j) (b i) (b j) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (b i) (b j) (b j) :=
    thirdFDeriv_swap_first hf _ _ _
  have h3 (i j : ι) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (b j) (b j) (b i) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (b i) (b j) (b j) :=
    (thirdFDeriv_swap_last hf _ _ _).trans (h2 i j)
  simp_rw [h2, h3]
  have hthree (a : ℝ) : a + a + a = 3 * a := by ring
  simp_rw [hthree, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

end YAND
