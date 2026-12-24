import YAND.Analysis.HessianOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Module
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι]

/-- A real diagonal operator in an actual orthonormal basis. -/
def orthonormalDiagonal (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, (innerSL ℝ (b i)).smulRight (c i • b i)

theorem orthonormalDiagonal_inner (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ)
    (x : E) (i : ι) :
    ⟪b i, orthonormalDiagonal b c x⟫_ℝ = c i * ⟪b i, x⟫_ℝ := by
  classical
  simp [orthonormalDiagonal, inner_sum,
    ContinuousLinearMap.smulRight_apply, inner_smul_right, b.inner_eq_ite, mul_comm]

variable [FiniteDimensional ℝ E]

/-- Positive eigenvalues follow from the actual positive quadratic form. -/
theorem positiveOperator_eigenvalue_pos (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetric)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪H x, x⟫_ℝ) (i : Fin (finrank ℝ E)) :
    0 < hH.eigenvalues rfl i := by
  have h := hpos (hH.eigenvectorBasis rfl i) ((hH.eigenvectorBasis rfl).orthonormal.ne_zero i)
  have he := hH.apply_eigenvectorBasis rfl i
  change H (hH.eigenvectorBasis rfl i) = _ at he
  rw [he] at h
  simpa [real_inner_smul_left, (hH.eigenvectorBasis rfl).inner_eq_ite] using h

/-- Strict positivity constructs an invertible change of coordinates with unit quadratic form.
The zero-dimensional case is included. -/
theorem exists_positiveOperator_normalization (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetric)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪H x, x⟫_ℝ) :
    ∃ A : E ≃L[ℝ] E, ∀ x : E, ⟪H (A x), A x⟫_ℝ = ‖x‖ ^ 2 := by
  classical
  let b := hH.eigenvectorBasis rfl
  let eig := hH.eigenvalues rfl
  let A := orthonormalDiagonal b (fun i => (Real.sqrt (eig i))⁻¹)
  have hl (i) : 0 < eig i := positiveOperator_eigenvalue_pos H hH hpos i
  have hcoord (x : E) (i) : ⟪b i, A x⟫_ℝ = (Real.sqrt (eig i))⁻¹ * ⟪b i, x⟫_ℝ :=
    orthonormalDiagonal_inner b _ x i
  have hHcoord (x : E) (i) : ⟪b i, H x⟫_ℝ = eig i * ⟪b i, x⟫_ℝ := by
    simpa [OrthonormalBasis.repr_apply_apply, b, eig] using
      hH.eigenvectorBasis_apply_self_apply rfl x i
  have hnorm (x : E) : ⟪H (A x), A x⟫_ℝ = ‖x‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, ← b.sum_sq_inner_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) (H (A x)), hHcoord, hcoord]
    have hs : Real.sqrt (eig i) ≠ 0 := (Real.sqrt_pos.2 (hl i)).ne'
    have hs₂ := Real.sq_sqrt (hl i).le
    field_simp
    nlinarith
  have hi : Function.Injective A := by
    intro x y hxy
    have hz : A (x - y) = 0 := by simp [hxy]
    have hn := hnorm (x - y)
    rw [hz, map_zero, inner_zero_left] at hn
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv, hnorm⟩

/-- The whitening map is derived from the actual Hessian, not supplied as a new hypothesis. -/
theorem exists_hessian_normalization {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z)
    (hpos : ∀ x : E, x ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z x x) :
    ∃ A : E ≃L[ℝ] E, ∀ x : E, fderiv ℝ (fderiv ℝ f) z (A x) (A x) = ‖x‖ ^ 2 := by
  obtain ⟨A, hA⟩ := exists_positiveOperator_normalization (hessianOperator f z)
    (hessianOperator_symmetric hf) (by simpa only [hessianOperator_inner] using hpos)
  exact ⟨A, fun x => by simpa only [hessianOperator_inner] using hA x⟩

end YAND
