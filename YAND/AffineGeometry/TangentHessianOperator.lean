import YAND.Analysis.HessianOperator
import YAND.AffineGeometry.QuadraticPotential

open InnerProductSpace Module Matrix
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual tangent Hessian operator is the orthogonal compression of the ambient Hessian. -/
noncomputable def tangentHessianOperator (f : E → ℝ) (x g : E) :
    gradientTangentSpace g →L[ℝ] gradientTangentSpace g :=
  (gradientTangentSpace g).orthogonalProjectionOnto.comp
    ((hessianOperator f x).comp (gradientTangentSpace g).subtypeL)

theorem tangentHessianOperator_inner (f : E → ℝ) (x g : E)
    (u v : gradientTangentSpace g) :
    ⟪tangentHessianOperator f x g u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u.val v.val := by
  change ⟪(gradientTangentSpace g).orthogonalProjectionOnto (hessianOperator f x u.val), v⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hessianOperator_inner]

theorem tangentHessianOperator_norm_le (f : E → ℝ) (x g : E) :
    ‖tangentHessianOperator f x g‖ ≤ ‖hessianOperator f x‖ := by
  apply (tangentHessianOperator f x g).opNorm_le_bound (norm_nonneg _)
  intro u
  change ‖(gradientTangentSpace g).orthogonalProjectionOnto (hessianOperator f x u.val)‖ ≤ _
  exact ((gradientTangentSpace g).norm_orthogonalProjectionOnto_apply_le _).trans
    ((hessianOperator f x).le_opNorm u.val)

theorem tangentHessianOperator_symmetric {f : E → ℝ} {x : E} (g : E)
    (hf : ContDiffAt ℝ 2 f x) : (tangentHessianOperator f x g).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪tangentHessianOperator f x g u, v⟫_ℝ = ⟪u, tangentHessianOperator f x g v⟫_ℝ
  have hc : ⟪u, tangentHessianOperator f x g v⟫_ℝ = ⟪tangentHessianOperator f x g v, u⟫_ℝ :=
    real_inner_comm _ _
  rw [hc, tangentHessianOperator_inner, tangentHessianOperator_inner]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace E] in
/-- The tangential frame really is orthonormal for the inherited Euclidean norm. -/
noncomputable def normalTangentOrthonormalBasis {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    OrthonormalBasis ι ℝ (gradientTangentSpace g) := by
  let bt := (Pi.basisFun ℝ ι).map (normalTangentCoordinates hg hb).toLinearEquiv
  apply bt.toOrthonormalBasis
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪(bt i).val, (bt j).val⟫_ℝ = _
  have hbt (k : ι) : (bt k).val = orthonormalCoordinateFrame b (Pi.single k 1, 0) := by
    simp only [bt, Module.Basis.map_apply, Pi.basisFun_apply]
    exact normalTangentCoordinates_apply hg hb (Pi.single k 1)
  rw [hbt, hbt, orthonormalCoordinateFrame_inner]
  simp [dotProduct, Pi.single_apply, eq_comm]

omit [CompleteSpace E] in
theorem normalTangentOrthonormalBasis_apply {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (i : ι) :
    (normalTangentOrthonormalBasis hg hb i).val =
      orthonormalCoordinateFrame b (Pi.single i 1, 0) := by
  simp only [normalTangentOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    Module.Basis.map_apply, Pi.basisFun_apply]
  exact normalTangentCoordinates_apply hg hb (Pi.single i 1)

theorem tangentHessianOperator_matrix {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 2 f x) :
    LinearMap.toMatrix (normalTangentOrthonormalBasis hg hb).toBasis
      (normalTangentOrthonormalBasis hg hb).toBasis (tangentHessianOperator f x g).toLinearMap =
      levelTangentHessian (normalCoordinateFunction b f x) 0 := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]
  change ⟪normalTangentOrthonormalBasis hg hb i,
    tangentHessianOperator f x g (normalTangentOrthonormalBasis hg hb j)⟫_ℝ = _
  have hc : ⟪normalTangentOrthonormalBasis hg hb i,
    tangentHessianOperator f x g (normalTangentOrthonormalBasis hg hb j)⟫_ℝ =
    ⟪tangentHessianOperator f x g (normalTangentOrthonormalBasis hg hb j),
      normalTangentOrthonormalBasis hg hb i⟫_ℝ := real_inner_comm _ _
  rw [hc, tangentHessianOperator_inner, normalTangentOrthonormalBasis_apply,
    normalTangentOrthonormalBasis_apply]
  rw [(hf.isSymmSndFDerivAt (by norm_num)).eq]
  exact (normalCoordinateFunction_secondFDeriv hf _ _).symm

end YAND

