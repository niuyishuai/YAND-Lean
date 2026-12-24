import YAND
noncomputable section
open Filter Module InnerProductSpace
open scoped Topology InnerProductSpace ContDiff
namespace ImplicitCubicValidation
open YAND

/-- A nonzero ambient cubic is exactly cancelled by the three mixed Hessian terms in dimension one. -/
theorem mixedCancellation :
    let cubic : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.mul ℝ ℝ)
    (toDual ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) - (1 / 3 : ℝ) •
      (toDual ℝ ℝ).symm (operatorTraceContraction (OrthonormalBasis.singleton Unit ℝ)
        (ContinuousLinearMap.id ℝ ℝ)
        ((toDual ℝ ℝ).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp ((3 : ℝ) • cubic))) = 0 := by
  dsimp only
  let cubic : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.mul ℝ ℝ)
  have hA (x y : ℝ) : ⟪(ContinuousLinearEquiv.refl ℝ ℝ)
      ((ContinuousLinearEquiv.refl ℝ ℝ) x), (ContinuousLinearEquiv.refl ℝ ℝ) y⟫_ℝ =
      (1 : ℝ) * ⟪x, y⟫_ℝ := by simp
  have hB (u v w : ℝ) : (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) u v w =
      ((3 : ℝ) • cubic) u v w / 1 -
        (⟪u, v⟫_ℝ * w + ⟪u, w⟫_ℝ * v + ⟪v, w⟫_ℝ * u) / 1 ^ 2 := by
    simp only [Real.inner_apply]
    change (0 : ℝ) = 3 * (u * (v * w)) / 1 - (u * v * w + u * w * v + v * w * u) / 1 ^ 2
    ring
  have he := implicitCubic_centroid_vector (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearEquiv.refl ℝ ℝ) (by norm_num : (1 : ℝ) ≠ 0) hA
    (OrthonormalBasis.singleton Unit ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 ((3 : ℝ) • cubic) hB
  simpa [cubic, show (1 : ℝ) + 2 = 3 by norm_num] using he.symm

theorem actualPotentialThird {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ}
    (hF : ContDiffAt ℝ 3 F 0) (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = 0)
    (hq : q ≠ 0)
    (hDF : fderiv ℝ F 0 = q • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hDΦ : fderiv ℝ Φ 0 = 0) (he : ∀ᶠ u in 𝓝 0, F (u, -Φ u) = F 0)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) 0 u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 (u, 0) (v, 0) (w, 0) / q -
      (fderiv ℝ (fderiv ℝ F) 0 (u, 0) (v, 0) * fderiv ℝ (fderiv ℝ F) 0 (w, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ F) 0 (u, 0) (w, 0) * fderiv ℝ (fderiv ℝ F) 0 (v, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ F) 0 (v, 0) (w, 0) * fderiv ℝ (fderiv ℝ F) 0 (u, 0) (0, 1)) / q ^ 2 :=
  normalAligned_sectionPotential_thirdFDeriv hF hΦ hΦ0 hq hDF hDΦ he u v w

end ImplicitCubicValidation
#print axioms ImplicitCubicValidation.mixedCancellation
#print axioms ImplicitCubicValidation.actualPotentialThird
