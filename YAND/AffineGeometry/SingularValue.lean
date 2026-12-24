import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
The least singular value is Mathlib's last singular value in the finite domain dimension.
The spectral theorem proves the lower norm bound, attainment and the inverse-norm identity.
The nontrivial-space assumption is necessary for a last finite-dimensional singular value.
-/

open scoped BigOperators
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def leastSingularValue (B : E ≃L[ℝ] E) : ℝ :=
  (B : E →L[ℝ] E).toLinearMap.singularValues (Module.finrank ℝ E - 1)

theorem last_singular_index_lt : Module.finrank ℝ E - 1 < Module.finrank ℝ E := by
  have hp : 0 < Module.finrank ℝ E := Module.finrank_pos
  omega

theorem leastSingularValue_pos (B : E ≃L[ℝ] E) : 0 < leastSingularValue B :=
  ((B : E →L[ℝ] E).toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
    B.injective) _ last_singular_index_lt

theorem leastSingularValue_mul_norm_le (B : E ≃L[ℝ] E) (x : E) :
    leastSingularValue B * ‖x‖ ≤ ‖B x‖ := by
  let S := (B : E →L[ℝ] E).toLinearMap
  let hS := S.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis rfl
  let i : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, last_singular_index_lt⟩
  have hσ : (leastSingularValue B)^2 = hS.eigenvalues rfl i := S.sq_singularValues_fin rfl i
  have hdiag (j : Fin (Module.finrank ℝ E)) :
      inner (𝕜 := ℝ) (b j) (S.adjoint (S x)) =
        hS.eigenvalues rfl j * inner (𝕜 := ℝ) (b j) x := by
    simpa only [b, OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq] using
      hS.eigenvectorBasis_apply_self_apply rfl x j
  have hnorm : ‖x‖^2 = ∑ j, (inner (𝕜 := ℝ) (b j) x)^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
  have himage : ‖B x‖^2 = ∑ j, hS.eigenvalues rfl j * (inner (𝕜 := ℝ) (b j) x)^2 := by
    calc
      _ = inner (𝕜 := ℝ) x (S.adjoint (S x)) := by
        rw [S.adjoint_inner_right, real_inner_self_eq_norm_sq]; rfl
      _ = ∑ j, inner (𝕜 := ℝ) x (b j) * inner (𝕜 := ℝ) (b j) (S.adjoint (S x)) :=
        (b.sum_inner_mul_inner _ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hdiag, real_inner_comm x (b j)]
        ring
  apply le_of_sq_le_sq _ (norm_nonneg (B x))
  rw [mul_pow, hnorm, Finset.mul_sum, himage]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [hσ]
  apply hS.eigenvalues_antitone rfl
  change (j : ℕ) ≤ Module.finrank ℝ E - 1
  exact Nat.le_sub_one_of_lt j.isLt

theorem exists_unit_minimum_expansion (B : E ≃L[ℝ] E) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖B v‖ = leastSingularValue B := by
  let S := (B : E →L[ℝ] E).toLinearMap
  let hS := S.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis rfl
  let i : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, last_singular_index_lt⟩
  have hn : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hσ : (leastSingularValue B)^2 = hS.eigenvalues rfl i := S.sq_singularValues_fin rfl i
  have he : S.adjoint (S (b i)) = hS.eigenvalues rfl i • b i :=
    hS.apply_eigenvectorBasis rfl i
  refine ⟨b i, hn, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg (B (b i))) (leastSingularValue_pos B).le).mp
  calc
    _ = inner (𝕜 := ℝ) (b i) (S.adjoint (S (b i))) := by
      rw [S.adjoint_inner_right, real_inner_self_eq_norm_sq]; rfl
    _ = hS.eigenvalues rfl i := by rw [he, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    _ = _ := hσ.symm

theorem leastSingularValue_eq_inv_norm (B : E ≃L[ℝ] E) :
    leastSingularValue B = 1 / ‖(B.symm : E →L[ℝ] E)‖ := by
  have hσ := leastSingularValue_pos B
  have hbound : ‖(B.symm : E →L[ℝ] E)‖ ≤ 1 / leastSingularValue B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have h := leastSingularValue_mul_norm_le B (B.symm y)
    simp only [B.apply_symm_apply] at h
    have hh : ‖B.symm y‖ ≤ ‖y‖ / leastSingularValue B :=
      (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using h)
    change ‖B.symm y‖ ≤ (1 / leastSingularValue B) * ‖y‖
    calc
      _ ≤ ‖y‖ / leastSingularValue B := hh
      _ = _ := by ring
  obtain ⟨v, hv, he⟩ := exists_unit_minimum_expansion B
  have hlow := (B.symm : E →L[ℝ] E).le_opNorm (B v)
  change ‖B.symm (B v)‖ ≤ ‖(B.symm : E →L[ℝ] E)‖ * ‖B v‖ at hlow
  simp only [B.symm_apply_apply, hv, he] at hlow
  have hup := (le_div_iff₀ hσ).mp hbound
  have hm : ‖(B.symm : E →L[ℝ] E)‖ * leastSingularValue B = 1 := le_antisymm hup hlow
  have hne : ‖(B.symm : E →L[ℝ] E)‖ ≠ 0 := by intro hz; simp [hz] at hm
  apply (eq_div_iff hne).mpr
  simpa [mul_comm] using hm

end YAND
