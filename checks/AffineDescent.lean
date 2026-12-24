import YAND

open Module Submodule
open scoped InnerProductSpace ContDiff
namespace AffineDescentValidation
open YAND

theorem theorem41 (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Paper.AffineNormalDescentClaim ι E :=
  Paper.affine_normal_descent ι E

private theorem normSquareHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z u v : E) : fderiv ℝ (fderiv ℝ (fun x : E => ‖x‖^2)) z u v = 2 * ⟪u, v⟫_ℝ := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have he : fderiv ℝ (fun x : E => ‖x‖^2) = (fun x => L x) := by
    funext x
    simp [L, fderiv_norm_sq_apply, two_smul]
  rw [he, L.fderiv]
  rfl

private theorem normSquareTangentNondegenerate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z g : E) :
    (gradientTangentHessian (fun x : E => ‖x‖^2) z g).Nondegenerate := by
  constructor
  · intro u hu
    have h := hu u
    change fderiv ℝ (fderiv ℝ (fun x : E => ‖x‖^2)) z u.val u.val = 0 at h
    rw [normSquareHessian, real_inner_self_eq_norm_sq] at h
    have hn : ‖u.val‖ = 0 := by nlinarith [norm_nonneg u.val]
    exact Subtype.ext (norm_eq_zero.mp hn)
  · intro u hu
    have h := hu u
    change fderiv ℝ (fderiv ℝ (fun x : E => ‖x‖^2)) z u.val u.val = 0 at h
    rw [normSquareHessian, real_inner_self_eq_norm_sq] at h
    have hn : ‖u.val‖ = 0 := by nlinarith [norm_nonneg u.val]
    exact Subtype.ext (norm_eq_zero.mp hn)

theorem actualCircleLevelSet (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) :
    ∃ ψ : (Fin 1 → ℝ) → ℝ, ContDiffAt ℝ 3 ψ 0 ∧ IsUnit (coordinateHessian ψ 0).det := by
  have hg : (2 : ℝ) • z ≠ 0 := smul_ne_zero (by norm_num) hz
  have hgrad : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖^2)
      (innerSL ℝ ((2 : ℝ) • z)) z := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  obtain ⟨_, _, ψ, _, hψ, _, _, hA, _, _⟩ := exists_normalAligned_levelGraph
    (ι := Fin 1) (by simp) (contDiff_norm_sq ℝ).contDiffAt hgrad hg
    (normSquareTangentNondegenerate z ((2 : ℝ) • z))
  exact ⟨ψ, hψ, hA⟩

theorem uniqueNegativeNormalComponent {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (z g : E) (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) :
    ∃! v : E, v ∈ levelAffineNormalLine f z g hdim hg ∧ ⟪‖g‖⁻¹ • g, v⟫_ℝ = -1 := by
  refine ⟨analyticAffineDirection f z g hdim hg,
    ⟨mem_span_singleton_self _, analyticAffineDirection_normalComponent f z g hdim hg⟩, ?_⟩
  intro v hv
  exact (levelAffineNormalLine_uniqueRepresentative f z g hdim hg v hv.1).mp hv.2

#print axioms theorem41
#print axioms actualCircleLevelSet
#print axioms uniqueNegativeNormalComponent
end AffineDescentValidation
