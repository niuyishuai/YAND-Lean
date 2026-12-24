import YAND.AffineGeometry.ImplicitGraphThird
import YAND.AffineGeometry.CoordinateHessian

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tangential block of the actual ambient Hessian in normal-aligned coordinates. -/
noncomputable def levelTangentHessian (f : (ι → ℝ) × ℝ → ℝ) (z : (ι → ℝ) × ℝ) :
    Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0) (Pi.single j 1, 0)

/-- Mixed tangent-normal entries of the actual ambient Hessian. -/
noncomputable def levelMixedHessian (f : (ι → ℝ) × ℝ → ℝ) (z : (ι → ℝ) × ℝ) : ι → ℝ :=
  fun i => fderiv ℝ (fderiv ℝ f) z (Pi.single i 1, 0) (0, 1)

/-- Tangential third derivative in direction k, with two remaining matrix indices. -/
noncomputable def levelTangentThird (f : (ι → ℝ) × ℝ → ℝ) (z : (ι → ℝ) × ℝ)
    (k : ι) : Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z
    (Pi.single k 1, 0) (Pi.single i 1, 0) (Pi.single j 1, 0)

theorem levelTangentHessian_symmetric {f : (ι → ℝ) × ℝ → ℝ} {z : (ι → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f z) : (levelTangentHessian f z).IsSymm := by
  ext i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem coordinateThird_eq_nested {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (i j k : ι) :
    coordinateThird ψ x i j k =
      fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x (Pi.single k 1) (Pi.single i 1) (Pi.single j 1) := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) x := h1.fderiv_right (by norm_num)
  have hh := ((h2.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i 1) x)).clm_apply (hasFDerivAt_const (Pi.single j 1) x)
  unfold coordinateThird coordinateHessian
  rw [hh.fderiv]
  simp

variable {f : (ι → ℝ) × ℝ → ℝ} {ψ : (ι → ℝ) → ℝ} {z : (ι → ℝ) × ℝ} {q : ℝ}

theorem normalAligned_coordinateHessian
    (hf : ContDiffAt ℝ 2 f z) (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) :
    coordinateHessian ψ z.1 = (-q⁻¹) • levelTangentHessian f z := by
  ext i j
  change fderiv ℝ (fderiv ℝ ψ) z.1 (Pi.single i 1) (Pi.single j 1) = _
  rw [normalAligned_implicitGraph_secondFDeriv hf hψ hz hq hD hDψ he]
  simp [levelTangentHessian, div_eq_mul_inv, mul_comm]

theorem normalAligned_coordinateHessian_fderiv
    (hf : ContDiffAt ℝ 3 f z) (hψ : ContDiffAt ℝ 3 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) (k : ι) :
    fderiv ℝ (coordinateHessian ψ) z.1 (Pi.single k 1) =
      (-q⁻¹) • levelTangentThird f z k + (q⁻¹)^2 •
        (levelMixedHessian f z k • levelTangentHessian f z +
         vecMulVec (levelTangentHessian f z *ᵥ Pi.single k 1) (levelMixedHessian f z) +
         vecMulVec (levelMixedHessian f z) (levelTangentHessian f z *ᵥ Pi.single k 1)) := by
  have hs := levelTangentHessian_symmetric (hf.of_le (by norm_num))
  ext i j
  rw [coordinateHessian_fderiv_entry hψ, coordinateThird_eq_nested hψ,
    normalAligned_implicitGraph_thirdFDeriv hf hψ hz hq hD hDψ he]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]
  change -levelTangentThird f z k i j / q +
    (levelTangentHessian f z k i * levelMixedHessian f z j +
     levelTangentHessian f z k j * levelMixedHessian f z i +
     levelTangentHessian f z i j * levelMixedHessian f z k) / q ^ 2 = _
  rw [hs.apply k i, hs.apply k j]
  ring

end YAND
