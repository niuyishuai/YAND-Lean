import YAND.AffineGeometry.TangentThirdCoordinates
import YAND.AffineGeometry.LevelNormalDirection

open Module Matrix InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem normalTangentOrthonormalBasis_repr {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (u : ι → ℝ) (i : ι) :
    (normalTangentOrthonormalBasis hg hb).repr (normalTangentCoordinates hg hb u) i = u i := by
  rw [OrthonormalBasis.repr_apply_apply]
  change ⟪(normalTangentOrthonormalBasis hg hb i).val,
    (normalTangentCoordinates hg hb u).val⟫_ℝ = _
  rw [normalTangentOrthonormalBasis_apply, normalTangentCoordinates_apply,
    orthonormalCoordinateFrame_inner]
  simp [dotProduct, Pi.single_apply]

omit [CompleteSpace E] in
theorem normalTangentCoordinates_of_repr {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (v : gradientTangentSpace g) :
    normalTangentCoordinates hg hb
      (fun i => (normalTangentOrthonormalBasis hg hb).repr v i) = v := by
  obtain ⟨u, rfl⟩ := (normalTangentCoordinates hg hb).surjective v
  congr 1
  funext i
  exact normalTangentOrthonormalBasis_repr hg hb u i

noncomputable def tangentMixedVector (f : E → ℝ) (x g : E) : gradientTangentSpace g :=
  (gradientTangentSpace g).orthogonalProjectionOnto (hessianOperator f x (‖g‖⁻¹ • g))

theorem tangentMixedVector_coordinates {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 2 f x) (i : ι) :
    (normalTangentOrthonormalBasis hg hb).repr (tangentMixedVector f x g) i =
      levelMixedHessian (normalCoordinateFunction b f x) 0 i := by
  rw [OrthonormalBasis.repr_apply_apply]
  change ⟪normalTangentOrthonormalBasis hg hb i,
    (gradientTangentSpace g).orthogonalProjectionOnto (hessianOperator f x (‖g‖⁻¹ • g))⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hs : ⟪hessianOperator f x (normalTangentOrthonormalBasis hg hb i).val, ‖g‖⁻¹ • g⟫_ℝ =
      ⟪(normalTangentOrthonormalBasis hg hb i).val, hessianOperator f x (‖g‖⁻¹ • g)⟫_ℝ :=
    hessianOperator_symmetric hf _ _
  rw [← hs, hessianOperator_inner, normalTangentOrthonormalBasis_apply,
    ← hb, ← orthonormalCoordinateFrame_normal]
  exact (normalCoordinateFunction_secondFDeriv hf _ _).symm

theorem tangentInverse_repr {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 2 f x)
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g) (v : gradientTangentSpace g) :
    (fun i => (normalTangentOrthonormalBasis hg hb).repr (Q.symm v) i) =
      (levelTangentHessian (normalCoordinateFunction b f x) 0)⁻¹ *ᵥ
        (fun i => (normalTangentOrthonormalBasis hg hb).repr v i) := by
  have h := LinearMap.toMatrix_mulVec_repr (normalTangentOrthonormalBasis hg hb).toBasis
    (normalTangentOrthonormalBasis hg hb).toBasis Q.symm.toLinearMap v
  rw [tangentInverse_matrix hg hb hf Q hQ] at h
  funext i
  simpa only [Matrix.mulVec, dotProduct, OrthonormalBasis.coe_toBasis_repr_apply,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] using congrFun h.symm i

/-- The actual coordinate-free tangent expression, using a basis only to construct its trace covector. -/
noncomputable def tangentAnalyticVector (f : E → ℝ) (x g : E)
    (b : OrthonormalBasis ι ℝ (gradientTangentSpace g))
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g) : gradientTangentSpace g :=
  Q.symm (tangentMixedVector f x g) - (‖g‖ / (Fintype.card ι + 2)) •
    Q.symm ((toDual ℝ (gradientTangentSpace g)).symm
      (operatorTraceContraction b Q.symm.toContinuousLinearMap (tangentThirdOperator f x g)))

theorem tangentCubicVector_coordinates {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 3 f x)
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g) (i : ι) :
    (normalTangentOrthonormalBasis hg hb).repr
      ((toDual ℝ (gradientTangentSpace g)).symm
        (operatorTraceContraction (normalTangentOrthonormalBasis hg hb)
          Q.symm.toContinuousLinearMap (tangentThirdOperator f x g))) i =
    trace ((levelTangentHessian (normalCoordinateFunction b f x) 0)⁻¹ *
      levelTangentThird (normalCoordinateFunction b f x) 0 i) := by
  rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, toDual_symm_apply]
  exact tangentCubicContraction_coordinates hg hb hf Q hQ i

theorem tangentAnalyticVector_coordinates {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 3 f x)
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g) :
    (fun i => (normalTangentOrthonormalBasis hg hb).repr
      (tangentAnalyticVector f x g (normalTangentOrthonormalBasis hg hb) Q) i) =
      (levelAffineDirection (normalCoordinateFunction b f x) 0 ‖g‖).1 := by
  let bt := normalTangentOrthonormalBasis hg hb
  let w := (toDual ℝ (gradientTangentSpace g)).symm
    (operatorTraceContraction bt Q.symm.toContinuousLinearMap (tangentThirdOperator f x g))
  have hm : (fun i => bt.repr (tangentMixedVector f x g) i) =
      levelMixedHessian (normalCoordinateFunction b f x) 0 := by
    funext i
    exact tangentMixedVector_coordinates hg hb (hf.of_le (by norm_num)) i
  have hw : (fun i => bt.repr w i) = fun i =>
      trace ((levelTangentHessian (normalCoordinateFunction b f x) 0)⁻¹ *
        levelTangentThird (normalCoordinateFunction b f x) 0 i) := by
    funext i
    exact tangentCubicVector_coordinates hg hb hf Q hQ i
  have hi1 := tangentInverse_repr hg hb (hf.of_le (by norm_num)) Q hQ (tangentMixedVector f x g)
  have hi2 := tangentInverse_repr hg hb (hf.of_le (by norm_num)) Q hQ w
  change (fun i => bt.repr (Q.symm (tangentMixedVector f x g) -
    (‖g‖ / (Fintype.card ι + 2)) • Q.symm w) i) = _
  have he : (fun i => bt.repr (Q.symm (tangentMixedVector f x g) -
    (‖g‖ / (Fintype.card ι + 2)) • Q.symm w) i) =
    (fun i => bt.repr (Q.symm (tangentMixedVector f x g)) i) -
      (‖g‖ / (Fintype.card ι + 2)) • (fun i => bt.repr (Q.symm w) i) := by
    funext i
    simp
  rw [he, hi1, hi2, hm, hw]
  simp only [levelAffineDirection, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem levelAffineDirection_tangentExpression {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {x g : E} (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (hf : ContDiffAt ℝ 3 f x)
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g) :
    orthonormalCoordinateFrame b (levelAffineDirection (normalCoordinateFunction b f x) 0 ‖g‖) =
      (tangentAnalyticVector f x g (normalTangentOrthonormalBasis hg hb) Q).val - ‖g‖⁻¹ • g := by
  have hv := normalTangentCoordinates_of_repr hg hb
    (tangentAnalyticVector f x g (normalTangentOrthonormalBasis hg hb) Q)
  rw [tangentAnalyticVector_coordinates hg hb hf Q hQ] at hv
  have hc := congrArg Subtype.val hv
  rw [normalTangentCoordinates_apply] at hc
  rw [← hc, ← hb, ← orthonormalCoordinateFrame_normal, ← map_sub]
  congr 1
  ext <;> simp [levelAffineDirection]

theorem tangentMixedVector_norm_le {f : E → ℝ} {x g : E} (hg : g ≠ 0) :
    ‖tangentMixedVector f x g‖ ≤ ‖hessianOperator f x‖ := by
  calc
    _ ≤ ‖hessianOperator f x (‖g‖⁻¹ • g)‖ :=
      (gradientTangentSpace g).norm_orthogonalProjectionOnto_apply_le _
    _ ≤ ‖hessianOperator f x‖ * ‖‖g‖⁻¹ • g‖ := (hessianOperator f x).le_opNorm _
    _ = _ := by simp [norm_smul, norm_ne_zero_iff.mpr hg]

omit [DecidableEq ι] in
theorem tangentAnalyticVector_norm_le (f : E → ℝ) (x g : E) (hg : g ≠ 0)
    (b : OrthonormalBasis ι ℝ (gradientTangentSpace g))
    (Q : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g) {m : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ) :
    ‖tangentAnalyticVector f x g b Q‖ ≤ ‖hessianOperator f x‖ / m +
      Fintype.card ι * ‖g‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ /
        ((Fintype.card ι + 2) * m ^ 2) := by
  let w := (toDual ℝ (gradientTangentSpace g)).symm
    (operatorTraceContraction b Q.symm.toContinuousLinearMap (tangentThirdOperator f x g))
  have hw : ‖w‖ ≤ Fintype.card ι / m * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
    rw [show ‖w‖ = ‖operatorTraceContraction b Q.symm.toContinuousLinearMap
      (tangentThirdOperator f x g)‖ from (toDual ℝ (gradientTangentSpace g)).symm.norm_map _]
    exact tangentCubicContraction_bound f x g b Q hm hQ
  have hb := (coercive_inverse_norm_apply_le Q hm hQ (tangentMixedVector f x g)).trans
    (mul_le_mul_of_nonneg_left (tangentMixedVector_norm_le hg) (inv_nonneg.mpr hm.le))
  have hc := (coercive_inverse_norm_apply_le Q hm hQ w).trans
    (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hm.le))
  have hq : 0 ≤ ‖g‖ / (Fintype.card ι + 2 : ℝ) := by positivity
  change ‖Q.symm (tangentMixedVector f x g) - (‖g‖ / (Fintype.card ι + 2)) • Q.symm w‖ ≤ _
  calc
    _ ≤ ‖Q.symm (tangentMixedVector f x g)‖ +
        ‖(‖g‖ / (Fintype.card ι + 2)) • Q.symm w‖ := norm_sub_le _ _
    _ = ‖Q.symm (tangentMixedVector f x g)‖ +
        (‖g‖ / (Fintype.card ι + 2)) * ‖Q.symm w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    _ ≤ m⁻¹ * ‖hessianOperator f x‖ + (‖g‖ / (Fintype.card ι + 2)) *
        (m⁻¹ * (Fintype.card ι / m * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖)) :=
      add_le_add hb (mul_le_mul_of_nonneg_left hc hq)
    _ = _ := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring

end YAND
