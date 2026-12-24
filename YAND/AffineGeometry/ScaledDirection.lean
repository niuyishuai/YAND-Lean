import YAND.AffineGeometry.NormalizedNewton
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Module

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual Newton vector; under the proved Hessian positivity this uses its genuine inverse. -/
noncomputable def newtonDirection (f : E → ℝ) (x : E) : E :=
  -(hessianOperator f x).inverse (gradient f x)

noncomputable def localAffineScale (f : E → ℝ) (x : E) : ℝ :=
  ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ / ‖gradient f x‖

/-- The locally scaled search vector, extended by zero at exact stationary points. -/
noncomputable def scaledAffineDirection (f : E → ℝ)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) : E := by
  classical
  exact if hg : gradient f x = 0 then 0 else
    localAffineScale f x • analyticAffineDirection f x (gradient f x) hdim hg

theorem scaledAffineDirection_of_ne (f : E → ℝ)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : gradient f x ≠ 0) :
    scaledAffineDirection f hdim x =
      localAffineScale f x • analyticAffineDirection f x (gradient f x) hdim hg := by
  simp [scaledAffineDirection, hg]

theorem scaledAffineDirection_of_stationary (f : E → ℝ)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x : E) (hg : gradient f x = 0) :
    scaledAffineDirection f hdim x = 0 := by
  simp [scaledAffineDirection, hg]

theorem localAffineScale_eq (f : E → ℝ) (x : E)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x) :
    localAffineScale f x = ⟪gradient f x, Q.symm (gradient f x)⟫_ℝ / ‖gradient f x‖ := by
  unfold localAffineScale
  rw [← hQ, ContinuousLinearMap.inverse_equiv]
  rfl

theorem newtonDirection_eq (f : E → ℝ) (x : E)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x) :
    newtonDirection f x = -Q.symm (gradient f x) := by
  unfold newtonDirection
  rw [← hQ, ContinuousLinearMap.inverse_equiv]
  rfl

/-- The exact cubic correction; the Newton identity is proved from actual Hessian compression. -/
theorem scaledAffineDirection_cubicCorrection (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : gradient f x ≠ 0)
    (hf : ContDiffAt ℝ 3 f x)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x)
    (P : gradientTangentSpace (gradient f x) ≃L[ℝ] gradientTangentSpace (gradient f x))
    (hP : P.toContinuousLinearMap = tangentHessianOperator f x (gradient f x))
    (ha : ⟪gradient f x, Q.symm (gradient f x)⟫_ℝ ≠ 0) :
    let _b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
    let hb := Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)
    let w := (toDual ℝ (gradientTangentSpace (gradient f x))).symm
      (operatorTraceContraction (normalTangentOrthonormalBasis hg hb)
        P.symm.toContinuousLinearMap (tangentThirdOperator f x (gradient f x)))
    scaledAffineDirection f hdim x - newtonDirection f x =
      -(localAffineScale f x * (‖gradient f x‖ / (Fintype.card ι + 2))) • (P.symm w).val := by
  dsimp only
  let g := gradient f x
  let b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
  have hb : b (Sum.inr ()) = ‖g‖⁻¹ • g :=
    Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)
  let w := (toDual ℝ (gradientTangentSpace g)).symm
    (operatorTraceContraction (normalTangentOrthonormalBasis hg hb)
      P.symm.toContinuousLinearMap (tangentThirdOperator f x g))
  have hd : analyticAffineDirection f x g hdim hg =
      (tangentAnalyticVector f x g (normalTangentOrthonormalBasis hg hb) P).val - ‖g‖⁻¹ • g :=
    levelAffineDirection_tangentExpression hg hb hf P hP
  have hn := normalizedNewton_tangentExpression f x g hg Q hQ P hP ha
  have hscaled : localAffineScale f x • ((P.symm (tangentMixedVector f x g)).val - ‖g‖⁻¹ • g) =
      newtonDirection f x := by
    rw [← hn, localAffineScale_eq f x Q hQ, smul_smul, newtonDirection_eq f x Q hQ]
    have he : (⟪g, Q.symm g⟫_ℝ / ‖g‖) * (‖g‖ / ⟪g, Q.symm g⟫_ℝ) = 1 := by
      have ha' : ⟪g, Q.symm g⟫_ℝ ≠ 0 := ha
      have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      field_simp [ha', hg']
    change ((⟪g, Q.symm g⟫_ℝ / ‖g‖) * (‖g‖ / ⟪g, Q.symm g⟫_ℝ)) • (-Q.symm g) = -Q.symm g
    rw [he, one_smul]
  rw [scaledAffineDirection_of_ne f hdim x hg]
  change localAffineScale f x • analyticAffineDirection f x g hdim hg - newtonDirection f x = _
  rw [hd, ← hscaled]
  change localAffineScale f x • ((P.symm (tangentMixedVector f x g)).val -
      (‖g‖ / (Fintype.card ι + 2)) • (P.symm w).val - ‖g‖⁻¹ • g) -
    localAffineScale f x • ((P.symm (tangentMixedVector f x g)).val - ‖g‖⁻¹ • g) = _
  module

theorem scaledAffineDirection_slope (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) :
    ⟪gradient f x, scaledAffineDirection f hdim x⟫_ℝ =
      -⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · rw [scaledAffineDirection_of_ne f hdim x hg, inner_smul_right,
      analyticAffineDirection_inner, localAffineScale]
    field_simp

theorem scaledAffineDirection_error_tangent (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) :
    ⟪gradient f x, scaledAffineDirection f hdim x - newtonDirection f x⟫_ℝ = 0 := by
  rw [inner_sub_right, scaledAffineDirection_slope, newtonDirection, inner_neg_right]
  ring

end YAND
