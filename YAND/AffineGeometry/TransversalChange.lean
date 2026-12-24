import YAND.AffineGeometry.ParametricGauss

namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

namespace AffineTransversal
variable {L : E →L[ℝ] F} (t s : AffineTransversal L)

/-- Change the transversal by a nonzero scale and a tangential displacement. -/
noncomputable def change (a : ℝ) (ha : a ≠ 0) (Z : E) : AffineTransversal L where
  vector := a • t.vector + L Z
  bijective := by
    let e : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
      ((ContinuousLinearEquiv.prodComm ℝ E ℝ).trans
        (((Units.mk0 a ha) • ContinuousLinearEquiv.refl ℝ ℝ).skewProd
          (ContinuousLinearEquiv.refl ℝ E) ((ContinuousLinearMap.id ℝ ℝ).smulRight Z))).trans
        (ContinuousLinearEquiv.prodComm ℝ ℝ E)
    convert (e.trans t.equiv).bijective using 1
    funext q
    simp [e, transversalMap_apply, smul_add, smul_smul, mul_comm,
      add_comm, add_left_comm]

theorem conormal_change {a : ℝ} (ha : a ≠ 0) (Z : E)
    (hv : s.vector = a • t.vector + L Z) (w : F) :
    s.conormal w = t.conormal w / a := by
  have h := congrArg t.conormal (s.decomposition w)
  simp only [hv, map_add, conormal_tangent, zero_add, map_smul,
    conormal_vector, smul_eq_mul, mul_one, add_zero] at h
  exact (eq_div_iff ha).2 h

theorem tangentProjection_change {a : ℝ} (ha : a ≠ 0) (Z : E)
    (hv : s.vector = a • t.vector + L Z) (w : F) :
    s.tangentProjection w = t.tangentProjection w - (t.conormal w / a) • Z := by
  have h := congrArg t.tangentProjection (s.decomposition w)
  rw [map_add, tangentProjection_tangent, map_smul, hv, map_add,
    map_smul, tangentProjection_vector, smul_zero, tangentProjection_tangent, zero_add,
    t.conormal_change s ha Z hv] at h
  exact eq_sub_iff_add_eq.mpr h

end AffineTransversal

variable {X : E → F} {x : E}

theorem fundamentalFormAt_change (t s : AffineTransversal (fderiv ℝ X x))
    {a : ℝ} (ha : a ≠ 0) (Z : E)
    (hv : s.vector = a • t.vector + fderiv ℝ X x Z) (u v : E) :
    fundamentalFormAt s u v = fundamentalFormAt t u v / a :=
  t.conormal_change s ha Z hv _

theorem inducedConnectionAt_change (t s : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {V : E → E} (hV : DifferentiableAt ℝ V x)
    {a : ℝ} (ha : a ≠ 0) (Z : E)
    (hv : s.vector = a • t.vector + fderiv ℝ X x Z) (u : E) :
    inducedConnectionAt s V u = inducedConnectionAt t V u -
      (fundamentalFormAt t u (V x) / a) • Z := by
  change s.tangentProjection (fderiv ℝ (fun y => fderiv ℝ X y (V y)) x u) = _
  rw [t.tangentProjection_change s ha Z hv, gauss_normal_coefficient t hX hV u]
  rfl

/-- The transversal connection transformation, computed from the actual differentiated field. -/
theorem transversalConnectionAt_change (t s : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {a : E → ℝ} {ξ : E → F} {Z : E → E}
    (ha : DifferentiableAt ℝ a x) (hξ : DifferentiableAt ℝ ξ x)
    (hZ : DifferentiableAt ℝ Z x) (hane : a x ≠ 0)
    (ht : t.vector = ξ x) (hs : s.vector = a x • ξ x + fderiv ℝ X x (Z x)) (u : E) :
    transversalConnectionAt s (fun y => a y • ξ y + fderiv ℝ X y (Z y)) u =
      (a x * transversalConnectionAt t ξ u + fderiv ℝ a x u +
        fundamentalFormAt t u (Z x)) / a x := by
  have hdX : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hv : s.vector = a x • t.vector + fderiv ℝ X x (Z x) := by rw [ht]; exact hs
  have hd : HasFDerivAt (fun y => a y • ξ y + fderiv ℝ X y (Z y))
      ((a x • fderiv ℝ ξ x + (fderiv ℝ a x).smulRight (ξ x)) +
        fderiv ℝ (fun y => fderiv ℝ X y (Z y)) x) x :=
    (ha.hasFDerivAt.smul hξ.hasFDerivAt).add (hdX.clm_apply hZ).hasFDerivAt
  change s.conormal (fderiv ℝ (fun y => a y • ξ y + fderiv ℝ X y (Z y)) x u) = _
  rw [t.conormal_change s hane (Z x) hv, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    ← ht, AffineTransversal.conormal_vector, smul_eq_mul, mul_one,
    gauss_normal_coefficient t hX hZ u]
  rfl

end YAND
