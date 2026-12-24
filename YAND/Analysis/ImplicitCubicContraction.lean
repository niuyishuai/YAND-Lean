import YAND.Analysis.ScaledTrace
noncomputable section
open Module InnerProductSpace
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- The three actual mixed terms contract to the dimension plus two, in the intrinsic tangent space. -/
theorem implicitCubic_normalized_sum (Q A : E ≃L[ℝ] E) {q : ℝ} (hq : q ≠ 0)
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = q * ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (m : E →L[ℝ] ℝ)
    (B T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v w : E, B u v w = T u v w / q -
      (⟪Q u, v⟫_ℝ * m w + ⟪Q u, w⟫_ℝ * m v + ⟪Q v, w⟫_ℝ * m u) / q ^ 2)
    (u : E) :
    ∑ j, B u (A (b j)) (A (b j)) =
      operatorTraceContraction b Q.symm.toContinuousLinearMap
        ((toDual ℝ E).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp T) u -
        ((Fintype.card ι : ℝ) + 2) * m u / q := by
  classical
  have hdiag (j) : ⟪Q (A (b j)), A (b j)⟫_ℝ = q := by
    rw [hA, b.inner_eq_ite]
    simp
  have hterm (j) : B u (A (b j)) (A (b j)) = T u (A (b j)) (A (b j)) / q -
      (2 * (⟪Q u, A (b j)⟫_ℝ * m (A (b j))) + q * m u) / q ^ 2 := by
    rw [hB, hdiag]
    ring
  have ht : operatorTraceContraction b Q.symm.toContinuousLinearMap
      ((toDual ℝ E).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp T) u =
      (∑ j, T u (A (b j)) (A (b j))) / q := by
    rw [operatorTraceContraction_apply, scaledNormalizedOperator_trace Q A hq hA b]
    change (∑ j, ⟪(toDual ℝ E).symm (T u (A (b j))), A (b j)⟫_ℝ) / q = _
    simp only [toDual_symm_apply]
  rw [ht]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, scaledNormalized_mixed_sum Q A hA b m u]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The centroid coefficient is precisely the inverse-Hessian mixed-minus-trace correction. -/
theorem implicitCubic_centroid_vector (Q A : E ≃L[ℝ] E) {q : ℝ} (hq : q ≠ 0)
    (hA : ∀ x y : E, ⟪Q (A x), A y⟫_ℝ = q * ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis ι ℝ E) (m : E →L[ℝ] ℝ)
    (B T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v w : E, B u v w = T u v w / q -
      (⟪Q u, v⟫_ℝ * m w + ⟪Q u, w⟫_ℝ * m v + ⟪Q v, w⟫_ℝ * m u) / q ^ 2) :
    (-1 / ((Fintype.card ι : ℝ) + 2)) •
      A (∑ i, (∑ j, B (A (b i)) (A (b j)) (A (b j))) • b i) =
    Q.symm ((toDual ℝ E).symm m) - (q / ((Fintype.card ι : ℝ) + 2)) •
      Q.symm ((toDual ℝ E).symm
        (operatorTraceContraction b Q.symm.toContinuousLinearMap
          ((toDual ℝ E).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp T))) := by
  apply Q.injective
  simp only [map_smul, map_sub, Q.apply_symm_apply]
  apply ext_inner_right ℝ
  intro u
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    toDual_symm_apply, toDual_symm_apply, scaledNormalizedCubic_inner Q A hA b B u,
    implicitCubic_normalized_sum Q A hq hA b m B T hB u]
  have hn : (Fintype.card ι : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

end YAND
