import YAND.Analysis.SphereNormalization
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Metric Module
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- An actual continuous trilinear form expanded in an orthonormal basis. -/
theorem trilinear_diagonal_basis_expansion (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    T x x x = ∑ i, ∑ j, ∑ k,
      (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ * ⟪b k, x⟫_ℝ) * T (b i) (b j) (b k) := by
  classical
  have h1 : T x x x = ∑ i, ⟪b i, x⟫_ℝ * T (b i) x x := by
    have h := congrArg (fun y : E => T y x x) (b.sum_repr' x)
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using h.symm
  have h2 (i : ι) : T (b i) x x = ∑ j, ⟪b j, x⟫_ℝ * T (b i) (b j) x := by
    have h := congrArg (fun y : E => T (b i) y x) (b.sum_repr' x)
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using h.symm
  have h3 (i j : ι) : T (b i) (b j) x = ∑ k, ⟪b k, x⟫_ℝ * T (b i) (b j) (b k) := by
    have h := congrArg (fun y : E => T (b i) (b j) y) (b.sum_repr' x)
    simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
  rw [h1]
  simp_rw [h2, h3, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The cubic angular first moment is a finite contraction of the proven fourth moments. -/
theorem sphere_cubic_moment_expansion (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    (∫ θ : sphere (0 : E) 1, ⟪v, (θ : E)⟫_ℝ * T θ θ θ ∂(volume : Measure E).toSphere) =
      ∑ i, ∑ j, ∑ k, T (b i) (b j) (b k) * sphereFourthMoment v (b i) (b j) (b k) := by
  classical
  have hp (θ : sphere (0 : E) 1) :
      ⟪v, (θ : E)⟫_ℝ * T θ θ θ =
        ∑ i, ∑ j, ∑ k, T (b i) (b j) (b k) *
          (⟪v, (θ : E)⟫_ℝ * ⟪b i, (θ : E)⟫_ℝ *
            ⟪b j, (θ : E)⟫_ℝ * ⟪b k, (θ : E)⟫_ℝ) := by
    rw [trilinear_diagonal_basis_expansion b T]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hp]
  rw [integral_finsetSum _ (fun _ _ => sphere_continuous_integrable _ (by fun_prop))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun _ _ => sphere_continuous_integrable _ (by fun_prop))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun _ _ => sphere_continuous_integrable _ (by fun_prop))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_const_mul _ _

end YAND
