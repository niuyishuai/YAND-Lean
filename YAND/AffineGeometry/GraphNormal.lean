import YAND.AffineGeometry.GraphFrame
import YAND.AffineGeometry.CoordinateHessian
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open Matrix
open scoped Matrix.Norms.Elementwise

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coordinateHessian_bilinear_apply (ψ : (ι → ℝ) → ℝ) (x u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ ψ) x u v = u ⬝ᵥ (coordinateHessian ψ x) *ᵥ v := by
  let B := (fderiv ℝ (fderiv ℝ ψ) x).toBilinForm
  have hm : LinearMap.BilinForm.toMatrix' B = coordinateHessian ψ x := by
    ext i j
    rfl
  rw [← hm, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  rfl

theorem coordinateCovector_apply (l : (ι → ℝ) →L[ℝ] ℝ) (u : ι → ℝ) :
    l u = u ⬝ᵥ (fun i => l (Pi.single i 1)) := by
  have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    l u = l (∑ i, u i • Pi.single i (1 : ℝ)) := congrArg l hu
    _ = u ⬝ᵥ (fun i => l (Pi.single i 1)) := by
      simp [map_sum, dotProduct, smul_eq_mul]

/-- Coordinates of the actual differential of the positive graph scale. -/
noncomputable def graphScaleDifferential (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => fderiv ℝ (fun y => affineGraphScale (coordinateHessian ψ y)) x (Pi.single i 1)

/-- The paper's explicit graph-normal point value; geometric compatibility is proved separately. -/
noncomputable def graphAffineNormal (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : (ι → ℝ) × ℝ :=
  let Z := -((coordinateHessian ψ x)⁻¹ *ᵥ graphScaleDifferential ψ x)
  (Z, affineGraphScale (coordinateHessian ψ x) + fderiv ℝ ψ x Z)

theorem graphAffineNormal_conormal (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    graphConormal (fderiv ℝ ψ x) (graphAffineNormal ψ x) =
      affineGraphScale (coordinateHessian ψ x) := by
  simp [graphAffineNormal]

theorem graphAffineNormal_positive {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : IsUnit (coordinateHessian ψ x).det) :
    0 < graphConormal (fderiv ℝ ψ x) (graphAffineNormal ψ x) := by
  rw [graphAffineNormal_conormal]
  exact affineGraphScale_pos hA

theorem graphAffineNormal_tangentialEquation {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : IsUnit (coordinateHessian ψ x).det) :
    (coordinateHessian ψ x) *ᵥ (graphAffineNormal ψ x).1 = -graphScaleDifferential ψ x := by
  change (coordinateHessian ψ x) *ᵥ (-((coordinateHessian ψ x)⁻¹ *ᵥ graphScaleDifferential ψ x)) = _
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

theorem graphAffineNormal_volume {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : IsUnit (coordinateHessian ψ x).det) :
    graphConormal (fderiv ℝ ψ x) (graphAffineNormal ψ x) =
      Real.sqrt |((graphConormal (fderiv ℝ ψ x) (graphAffineNormal ψ x))⁻¹ •
        coordinateHessian ψ x).det| := by
  rw [graphAffineNormal_conormal]
  exact affineGraphScale_volume hA

theorem graphAffineNormal_correction {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : IsUnit (coordinateHessian ψ x).det) (u : ι → ℝ) :
    fderiv ℝ (fun y => affineGraphScale (coordinateHessian ψ y)) x u +
      fderiv ℝ (fderiv ℝ ψ) x u (graphAffineNormal ψ x).1 = 0 := by
  rw [coordinateHessian_bilinear_apply, graphAffineNormal_tangentialEquation hA,
    coordinateCovector_apply]
  change (u ⬝ᵥ graphScaleDifferential ψ x) + (u ⬝ᵥ -graphScaleDifferential ψ x) = 0
  simp

theorem graphAffineNormal_unique {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : IsUnit (coordinateHessian ψ x).det) (ξ : (ι → ℝ) × ℝ)
    (hpos : 0 < graphConormal (fderiv ℝ ψ x) ξ)
    (hvol : graphConormal (fderiv ℝ ψ x) ξ =
      Real.sqrt |((graphConormal (fderiv ℝ ψ x) ξ)⁻¹ • coordinateHessian ψ x).det|)
    (htan : (coordinateHessian ψ x) *ᵥ ξ.1 = -graphScaleDifferential ψ x) :
    ξ = graphAffineNormal ψ x := by
  have ha := affineGraphScale_unique_of_volume hA hpos hvol
  have hz := congrArg (fun v => (coordinateHessian ψ x)⁻¹ *ᵥ v) htan
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hz
  apply Prod.ext
  · exact hz
  · change ξ.2 = affineGraphScale (coordinateHessian ψ x) +
      fderiv ℝ ψ x (-((coordinateHessian ψ x)⁻¹ *ᵥ graphScaleDifferential ψ x))
    rw [← hz]
    simp only [graphConormal_apply] at ha
    linarith

/-- The pointwise correction condition is stated with the actual differential and Hessian. -/
theorem graphAffineNormal_unique_of_correction {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : IsUnit (coordinateHessian ψ x).det) (ξ : (ι → ℝ) × ℝ)
    (hpos : 0 < graphConormal (fderiv ℝ ψ x) ξ)
    (hvol : graphConormal (fderiv ℝ ψ x) ξ =
      Real.sqrt |((graphConormal (fderiv ℝ ψ x) ξ)⁻¹ • coordinateHessian ψ x).det|)
    (hcorr : ∀ u, fderiv ℝ (fun y => affineGraphScale (coordinateHessian ψ y)) x u +
      fderiv ℝ (fderiv ℝ ψ) x u ξ.1 = 0) :
    ξ = graphAffineNormal ψ x := by
  apply graphAffineNormal_unique hA ξ hpos hvol
  ext i
  have hi := hcorr (Pi.single i 1)
  rw [coordinateHessian_bilinear_apply] at hi
  simp only [single_dotProduct, one_mul] at hi
  change (coordinateHessian ψ x *ᵥ ξ.1) i = -graphScaleDifferential ψ x i
  unfold graphScaleDifferential
  linarith

theorem graphAffineNormal_existsUnique {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (hA : IsUnit (coordinateHessian ψ x).det) :
    DifferentiableAt ℝ (coordinateHessian ψ) x ∧
    ∃! ξ : (ι → ℝ) × ℝ,
      0 < graphConormal (fderiv ℝ ψ x) ξ ∧
      graphConormal (fderiv ℝ ψ x) ξ =
        Real.sqrt |((graphConormal (fderiv ℝ ψ x) ξ)⁻¹ • coordinateHessian ψ x).det| ∧
      ∀ u, fderiv ℝ (fun y => affineGraphScale (coordinateHessian ψ y)) x u +
        fderiv ℝ (fderiv ℝ ψ) x u ξ.1 = 0 := by
  refine ⟨(coordinateHessian_contDiffAt hψ).differentiableAt (by simp),
    graphAffineNormal ψ x, ⟨graphAffineNormal_positive hA,
      graphAffineNormal_volume hA, graphAffineNormal_correction hA⟩, ?_⟩
  intro ξ hξ
  exact graphAffineNormal_unique_of_correction hA ξ hξ.1 hξ.2.1 hξ.2.2

end YAND
