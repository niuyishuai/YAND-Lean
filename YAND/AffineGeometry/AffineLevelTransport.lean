import YAND.AffineGeometry.GradientTangent
import YAND.AffineGeometry.SecondDerivativeChain
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Set Submodule
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The source covector acts on a displacement exactly as the target covector acts on its image. -/
theorem affineGradient_pairing (B : E ≃L[ℝ] E) (b : E) {φ : E → ℝ} {x g q : E}
    (hg : HasFDerivAt (fun u => φ (B u + b)) (innerSL ℝ g) x)
    (hq : HasFDerivAt φ (innerSL ℝ q) (B x + b)) (w : E) :
    ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ :=
  congrArg (fun L : E →L[ℝ] ℝ => L w)
    (hg.unique (show HasFDerivAt (fun u => φ (B u + b))
      ((innerSL ℝ q).comp B.toContinuousLinearMap) x from hq.comp x (B.hasFDerivAt.add_const b)))

/-- Both derivatives of a scalar function in affine coordinates. -/
theorem affinePullback_derivatives (B : E ≃L[ℝ] E) (b x : E) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ (B x + b)) :
    let F := fun u => B u + b
    gradient (φ ∘ F) x = B.toContinuousLinearMap.adjoint (gradient φ (F x)) ∧
    ∀ u v, fderiv ℝ (fderiv ℝ (φ ∘ F)) x u v = fderiv ℝ (fderiv ℝ φ) (F x) (B u) (B v) := by
  let F := fun u => B u + b
  have hF (u : E) : HasFDerivAt F B.toContinuousLinearMap u := B.hasFDerivAt.add_const b
  have h2F : ContDiff ℝ 2 F := B.contDiff.add contDiff_const
  have hD : fderiv ℝ F = fun _ => B.toContinuousLinearMap := funext fun u => (hF u).fderiv
  constructor
  · apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left]
    exact congrArg (fun L : E →L[ℝ] ℝ => L w)
      ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp x (hF x)).fderiv
  · intro u v
    change fderiv ℝ (fderiv ℝ (φ ∘ F)) x u v = _
    rw [secondFDeriv_fun_comp (φ := F) (x := x) hφ h2F.contDiffAt, hD]
    simp [F]

omit [FiniteDimensional ℝ E] in
/-- An invertible change preserves regularity of the level under the covector pairing. -/
theorem affinePairing_regular_iff (B : E ≃L[ℝ] E) {g q : E}
    (h : ∀ w, ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ) : g ≠ 0 ↔ q ≠ 0 := by
  suffices g = 0 ↔ q = 0 from not_congr this
  constructor
  · rintro rfl
    have e := h (B.symm q)
    simpa [real_inner_self_eq_norm_sq] using e.symm
  · rintro rfl
    have e := h g
    simpa [real_inner_self_eq_norm_sq] using e

/-- The linear part restricts to an isomorphism of the two level-set tangent spaces. -/
def affineTangentEquiv (B : E ≃L[ℝ] E) {g q : E}
    (h : ∀ w, ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ) :
    gradientTangentSpace g ≃L[ℝ] gradientTangentSpace q := by
  have hm (w : E) : B w ∈ gradientTangentSpace q ↔ w ∈ gradientTangentSpace g := by
    rw [mem_orthogonal_singleton_iff_inner_right, mem_orthogonal_singleton_iff_inner_right, h]
  let L := (B.toLinearMap.comp (gradientTangentSpace g).subtype).codRestrict
    (gradientTangentSpace q) (fun w => (hm w).mpr w.property)
  exact (LinearEquiv.ofBijective L ⟨fun u v huv => Subtype.ext (B.injective (congrArg Subtype.val huv)),
    fun v => ⟨⟨B.symm v, (hm _).mp (by simpa only [B.apply_symm_apply] using v.property)⟩,
      Subtype.ext (B.apply_symm_apply v)⟩⟩).toContinuousLinearEquiv

@[simp] theorem affineTangentEquiv_apply (B : E ≃L[ℝ] E) {g q : E}
    (h : ∀ w, ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ) (u : gradientTangentSpace g) :
    ((affineTangentEquiv B h u : gradientTangentSpace q) : E) = B u := rfl

end YAND
