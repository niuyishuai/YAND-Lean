import YAND.Analysis.TraceContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Module InnerProductSpace
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem scaledNormalizedOperator_trace (Q A : E ≃L[ℝ] E) {q : ℝ} (hq : q ≠ 0)
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = q * ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    LinearMap.trace ℝ E (Q.symm.toContinuousLinearMap.comp T).toLinearMap =
      (∑ i, ⟪T (A (b i)), A (b i)⟫_ℝ) / q := by
  rw [← LinearMap.trace_conj' (Q.symm.toContinuousLinearMap.comp T).toLinearMap
    A.symm.toLinearEquiv, LinearMap.trace_eq_sum_inner _ b, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i, A.symm (Q.symm (T (A (b i))))⟫_ℝ = _
  have he := hA (A.symm (Q.symm (T (A (b i))))) (b i)
  simp only [A.apply_symm_apply, Q.apply_symm_apply] at he
  rw [real_inner_comm (A.symm (Q.symm (T (A (b i))))) (b i), he]
  field_simp

theorem normalizedCubic_inner_reconstruction (A : E ≃L[ℝ] E)
    (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    ⟪∑ i, (∑ j, B (A (b i)) (A (b j)) (A (b j))) • b i, A.symm u⟫_ℝ =
      ∑ j, B u (A (b j)) (A (b j)) := by
  rw [sum_inner]
  simp only [real_inner_smul_left, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrArg (fun w : E => B (A w) (A (b j)) (A (b j))) (b.sum_repr' (A.symm u))
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, A.apply_symm_apply] at he
  simpa only [mul_comm] using he

theorem scaledNormalizedCubic_inner (Q A : E ≃L[ℝ] E) {q : ℝ}
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = q * ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    ⟪Q (A (∑ i, (∑ j, B (A (b i)) (A (b j)) (A (b j))) • b i)), u⟫_ℝ =
      q * ∑ j, B u (A (b j)) (A (b j)) := by
  have he := hA (∑ i, (∑ j, B (A (b i)) (A (b j)) (A (b j))) • b i) (A.symm u)
  simpa only [A.apply_symm_apply, normalizedCubic_inner_reconstruction] using he

theorem scaledNormalized_mixed_sum (Q A : E ≃L[ℝ] E) {q : ℝ}
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = q * ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (m : E →L[ℝ] ℝ) (u : E) :
    ∑ j, ⟪Q u, A (b j)⟫_ℝ * m (A (b j)) = q * m u := by
  have hc (j) : ⟪Q u, A (b j)⟫_ℝ = q * ⟪b j, A.symm u⟫_ℝ := by
    simpa only [A.apply_symm_apply, real_inner_comm (b j) (A.symm u)] using hA (A.symm u) (b j)
  simp_rw [hc, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have he := congrArg (fun w : E => m (A w)) (b.sum_repr' (A.symm u))
  simpa only [map_sum, map_smul, smul_eq_mul, A.apply_symm_apply] using he

end YAND
