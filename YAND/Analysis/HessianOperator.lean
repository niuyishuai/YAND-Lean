import YAND.AffineGeometry.GradientTangent
import Mathlib.Analysis.Calculus.Gradient.Basic

open InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual Hessian, obtained from the second Fréchet derivative by standard Riesz duality. -/
noncomputable def hessianOperator (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x)

theorem hessianOperator_inner (f : E → ℝ) (x u v : E) :
    ⟪hessianOperator f x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v :=
  continuousLinearMapOfBilin_apply _ _ _

theorem hessianOperator_apply_norm (f : E → ℝ) (x u : E) :
    ‖hessianOperator f x u‖ = ‖fderiv ℝ (fderiv ℝ f) x u‖ :=
  (toDual ℝ E).symm.norm_map _

theorem hessianOperator_norm (f : E → ℝ) (x : E) :
    ‖hessianOperator f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  exact (hessianOperator f x).opNorm_ext _ (hessianOperator_apply_norm f x)

theorem hessianOperator_contDiffAt {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 1 (hessianOperator f) x := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := h1.fderiv_right (by norm_num)
  exact contDiffAt_const.clm_comp h2

theorem gradient_hasFDerivAt {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  hf.hasGradientAt.hasFDerivAt

theorem gradient_contDiffAt {f : E → ℝ} {x : E} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (gradient f) x := by
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (hf.fderiv_right le_rfl)

theorem gradient_hasFDerivAt_hessian {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : HasFDerivAt (gradient f) (hessianOperator f x) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    (hd.differentiableAt (by norm_num)).hasFDerivAt

theorem hessianOperator_symmetric {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    (hessianOperator f x).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪hessianOperator f x u, v⟫_ℝ = ⟪u, hessianOperator f x v⟫_ℝ
  have hc : ⟪u, hessianOperator f x v⟫_ℝ = ⟪hessianOperator f x v, u⟫_ℝ := real_inner_comm _ _
  rw [hc, hessianOperator_inner, hessianOperator_inner]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

end YAND

