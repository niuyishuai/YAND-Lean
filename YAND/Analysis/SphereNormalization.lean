import YAND.Analysis.SphereFourth
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory Metric Module
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- The coefficient is determined by the actual surface mass, including dimension one. -/
theorem sphereFourthMoment_coefficient (b : OrthonormalBasis ι ℝ E) (i₀ : ι) :
    spherePowerMoment (b i₀) 4 / 3 =
      (volume : Measure E).toSphere.real Set.univ /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have hsum (θ : sphere (0 : E) 1) :
      (∑ i, ∑ j, ⟪b i, (θ : E)⟫_ℝ * ⟪b i, (θ : E)⟫_ℝ *
        ⟪b j, (θ : E)⟫_ℝ * ⟪b j, (θ : E)⟫_ℝ) = 1 := by
    have hn : ‖(θ : E)‖ = 1 := by simp
    have hp (i j : ι) : ⟪b i, (θ : E)⟫_ℝ * ⟪b i, (θ : E)⟫_ℝ *
        ⟪b j, (θ : E)⟫_ℝ * ⟪b j, (θ : E)⟫_ℝ =
          ⟪b i, (θ : E)⟫_ℝ ^ 2 * ⟪b j, (θ : E)⟫_ℝ ^ 2 := by ring
    simp_rw [hp, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [b.sum_sq_inner_right, hn]
    norm_num
  have hI : (∑ i, ∑ j, sphereFourthMoment (b i) (b i) (b j) (b j)) =
      (volume : Measure E).toSphere.real Set.univ := by
    have hh := integral_congr_ae (μ := (volume : Measure E).toSphere)
      (Filter.Eventually.of_forall hsum)
    have hIn (i : ι) : Integrable (fun θ : sphere (0 : E) 1 => ∑ j,
        ⟪b i, (θ : E)⟫_ℝ * ⟪b i, (θ : E)⟫_ℝ * ⟪b j, (θ : E)⟫_ℝ * ⟪b j, (θ : E)⟫_ℝ)
        (volume : Measure E).toSphere := sphere_continuous_integrable _ (by fun_prop)
    have hJ (i : ι) : (∫ θ : sphere (0 : E) 1, ∑ j,
        ⟪b i, (θ : E)⟫_ℝ * ⟪b i, (θ : E)⟫_ℝ * ⟪b j, (θ : E)⟫_ℝ * ⟪b j, (θ : E)⟫_ℝ
        ∂(volume : Measure E).toSphere) = ∑ j, sphereFourthMoment (b i) (b i) (b j) (b j) :=
      integral_finsetSum _ (fun j _ => sphereFourth_integrable (b i) (b i) (b j) (b j))
    rw [integral_finsetSum _ (fun i _ => hIn i)] at hh
    simp_rw [hJ] at hh
    simpa only [integral_const, smul_eq_mul, mul_one] using hh
  have hp (i j : ι) : sphereFourthMoment (b i) (b i) (b j) (b j) =
      spherePowerMoment (b i₀) 4 / 3 * (1 + if i = j then 2 else 0) := by
    rw [sphereFourthMoment_pairing_of_unit (b.norm_eq_one i₀)]
    by_cases h : i = j <;> norm_num [h, b.inner_eq_ite]
  simp_rw [hp, ← Finset.mul_sum] at hI
  simp [Finset.sum_add_distrib] at hI
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i₀⟩
    exact_mod_cast Fintype.card_pos
  apply (eq_div_iff (by positivity : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) ≠ 0)).2
  rw [Measure.toSphere_real_apply_univ]
  nlinarith [hI]

/-- The full fourth-moment tensor of the standard spherical surface measure. -/
theorem sphereFourthMoment_formula [Nonempty ι] (b : OrthonormalBasis ι ℝ E)
    (u v w z : E) :
    sphereFourthMoment u v w z =
      (volume : Measure E).toSphere.real Set.univ /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) *
      (⟪u, v⟫_ℝ * ⟪w, z⟫_ℝ + ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ + ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  rw [sphereFourthMoment_pairing_of_unit (b.norm_eq_one i₀), sphereFourthMoment_coefficient b i₀]

end YAND
