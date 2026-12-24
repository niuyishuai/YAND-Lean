import YAND.AffineGeometry.ParametricVolume
import Mathlib.LinearAlgebra.Alternating.Basic

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The induced alternating volume form in the actual parameter coordinates. -/
noncomputable def parametricInducedVolumeForm
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ) :
    (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ :=
  (transversalFrameMatrix L ξ).det • Matrix.detRowAlternating

/-- The oriented metric volume form; its absolute value is the metric density. -/
noncomputable def parametricMetricVolumeForm (H : Matrix ι ι ℝ) :
    (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ :=
  Real.sqrt |H.det| • Matrix.detRowAlternating

theorem parametricInducedVolumeForm_apply
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (v : Matrix ι ι ℝ) :
    parametricInducedVolumeForm L ξ v =
      Matrix.det (Matrix.of fun i j => Sum.elim (fun k => L (v k) i) (fun _ : Unit => ξ i) j) := by
  have he : (Matrix.of fun i j => Sum.elim (fun k => L (v k) i) (fun _ : Unit => ξ i) j) =
      transversalFrameMatrix L ξ * Matrix.fromBlocks vᵀ 0 0 (1 : Matrix Unit Unit ℝ) := by
    ext i j
    change Sum.elim (fun k => L (v k) i) (fun _ : Unit => ξ i) j =
      (transversalFrameMatrix L ξ *ᵥ
        (fun k => Matrix.fromBlocks vᵀ 0 0 (1 : Matrix Unit Unit ℝ) k j)) i
    rw [transversalFrameMatrix_mulVec]
    cases j with
    | inl j => simp [Matrix.transpose_apply]
    | inr j =>
      cases j
      simp
      change L 0 i = 0
      simp
  rw [he, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_transpose]
  rfl

theorem parametricVolumeForms_eq_iff
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (H : Matrix ι ι ℝ) :
    parametricInducedVolumeForm L ξ = parametricMetricVolumeForm H ↔
      (transversalFrameMatrix L ξ).det = Real.sqrt |H.det| := by
  constructor
  · intro he
    have h := congrArg (fun ω : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ => ω (fun i => Pi.single i 1)) he
    have hb : (Matrix.of fun i => Pi.single i (1 : ℝ)) = (1 : Matrix ι ι ℝ) := by
      ext i j
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    change (transversalFrameMatrix L ξ).det * (Matrix.of fun i => Pi.single i (1 : ℝ)).det =
      Real.sqrt |H.det| * (Matrix.of fun i => Pi.single i (1 : ℝ)).det at h
    simpa only [hb, Matrix.det_one, mul_one] using h
  · intro he
    unfold parametricInducedVolumeForm parametricMetricVolumeForm
    rw [he]

theorem parametricMetricVolumeForm_density (H : Matrix ι ι ℝ) (v : Matrix ι ι ℝ) :
    |parametricMetricVolumeForm H v| = Real.sqrt |(v * H * vᵀ).det| := by
  change |Real.sqrt |H.det| * v.det| = _
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose]
  have he : v.det * H.det * v.det = v.det ^ 2 * H.det := by ring
  rw [he, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_abs]
  exact mul_comm _ _

end YAND
