import YAND.AffineGeometry.NormalCoordinateFunction
import YAND.AffineGeometry.ImplicitGraphNormal

open Module Matrix
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalCoordinateFunction_thirdFDeriv {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 3 f z) (w u v : (ι → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (normalCoordinateFunction b f z))) 0 w u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (orthonormalCoordinateFrame b w)
        (orthonormalCoordinateFrame b u) (orthonormalCoordinateFrame b v) := by
  let φ : (ι → ℝ) × ℝ → E := fun w => z + orthonormalCoordinateFrame b w
  have hd : fderiv ℝ φ = (fun _ => (orthonormalCoordinateFrame b).toContinuousLinearMap) := by
    funext w
    exact ((orthonormalCoordinateFrame b).hasFDerivAt.const_add z).fderiv
  have hdd : fderiv ℝ (fderiv ℝ φ) 0 = 0 := by
    rw [hd]
    simp
  have hddd : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) 0 = 0 := by
    have he : fderiv ℝ (fderiv ℝ φ) = (fun _ => 0) := by
      funext w
      rw [hd]
      simp
    rw [he]
    simp
  have hc : ContDiffAt ℝ 3 φ 0 := contDiffAt_const.add (orthonormalCoordinateFrame b).contDiff.contDiffAt
  have hfc : ContDiffAt ℝ 3 f (φ 0) := by simpa [φ] using hf
  change fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ φ))) 0 w u v = _
  rw [thirdFDeriv_fun_comp hfc hc w u v, hddd, hdd, hd]
  simp [φ]

variable [DecidableEq ι]

/-- A row of the full Hessian splits into its actual tangent and mixed blocks. -/
theorem levelHessian_row_apply (f : (ι → ℝ) × ℝ → ℝ) (z w : (ι → ℝ) × ℝ) (i : ι) :
    fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0) w =
      (levelTangentHessian f z *ᵥ w.1) i + w.2 * levelMixedHessian f z i := by
  let l := (fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0)).comp
    (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)
  have hu := coordinateCovector_apply l w.1
  have hw : w = (w.1, 0) + w.2 • ((0, 1) : (ι → ℝ) × ℝ) := by
    ext <;> simp
  calc
    _ = fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0)
        ((w.1, 0) + w.2 • ((0, 1) : (ι → ℝ) × ℝ)) :=
      congrArg (fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0)) hw
    _ = fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0) (w.1, 0) +
        w.2 * fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0) (0, 1) := by
      rw [map_add, map_smul]
      rfl
    _ = _ := by
      change l w.1 + w.2 * levelMixedHessian f z i = _
      rw [hu]
      simp only [l, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        Matrix.mulVec, dotProduct, levelTangentHessian]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- With zero cubic jet, the normalized analytical direction is characterized by the Hessian rows. -/
theorem levelAffineDirection_eq_of_zero_third
    {f : (ι → ℝ) × ℝ → ℝ} {z w : (ι → ℝ) × ℝ} (q : ℝ)
    (hH : IsUnit (levelTangentHessian f z).det)
    (h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z = 0)
    (hw : w.2 = -1)
    (hrow : ∀ i, fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0) w = 0) :
    levelAffineDirection f z q = w := by
  have ht (k : ι) : levelTangentThird f z k = 0 := by
    ext i j
    simp [levelTangentThird, h3]
  have hm : levelTangentHessian f z *ᵥ w.1 = levelMixedHessian f z := by
    funext i
    have h := hrow i
    rw [levelHessian_row_apply, hw] at h
    linarith
  have hinv : (levelTangentHessian f z)⁻¹ *ᵥ levelMixedHessian f z = w.1 := by
    rw [← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, Matrix.one_mulVec]
  have htall : (fun k => trace ((levelTangentHessian f z)⁻¹ * levelTangentThird f z k)) = 0 := by
    funext k
    simp [ht]
  apply Prod.ext
  · simpa [levelAffineDirection, htall] using hinv
  · exact hw.symm

end YAND
