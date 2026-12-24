import YAND.AffineGeometry.GraphNormal
import YAND.AffineGeometry.GraphDifferential
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix
open scoped Matrix.Norms.Elementwise

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The columns are the graph coordinate tangents followed by the transversal. -/
def graphFrameMatrix (p : (ι → ℝ) →L[ℝ] ℝ) (ξ : (ι → ℝ) × ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 (Matrix.of (fun i (_ : Unit) => ξ.1 i))
    (Matrix.of (fun (_ : Unit) j => p (Pi.single j 1))) (Matrix.of (fun (_ _ : Unit) => ξ.2))

theorem graphFrameMatrix_tangentColumn (p : (ι → ℝ) →L[ℝ] ℝ) (ξ : (ι → ℝ) × ℝ)
    (j : ι) (k : ι ⊕ Unit) :
    graphFrameMatrix p ξ k (Sum.inl j) =
      Sum.elim (graphTangent p (Pi.single j 1)).1
        (fun _ => (graphTangent p (Pi.single j 1)).2) k := by
  cases k with
  | inl i =>
    change (1 : Matrix ι ι ℝ) i j = (Pi.single j (1 : ℝ) : ι → ℝ) i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  | inr i => rfl

omit [Fintype ι] in
theorem graphFrameMatrix_transversalColumn (p : (ι → ℝ) →L[ℝ] ℝ)
    (ξ : (ι → ℝ) × ℝ) (k : ι ⊕ Unit) :
    graphFrameMatrix p ξ k (Sum.inr ()) = Sum.elim ξ.1 (fun _ => ξ.2) k := by
  cases k <;> rfl

theorem graphFrameMatrix_det (p : (ι → ℝ) →L[ℝ] ℝ) (ξ : (ι → ℝ) × ℝ) :
    (graphFrameMatrix p ξ).det = graphConormal p ξ := by
  rw [graphFrameMatrix, Matrix.det_fromBlocks_one₁₁, Matrix.det_eq_elem_of_subsingleton _ ()]
  change ξ.2 - (∑ i, p (Pi.single i 1) * ξ.1 i) = ξ.2 - p ξ.1
  rw [coordinateCovector_apply p ξ.1]
  unfold dotProduct
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Transversal coefficients of the actual derivatives of the graph coordinate tangents. -/
noncomputable def graphFundamentalMatrix (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (ξ : (ι → ℝ) × ℝ) : Matrix ι ι ℝ := fun i j =>
  graphConormal (fderiv ℝ ψ x)
    (fderiv ℝ (fun y => graphTangent (fderiv ℝ ψ y) (Pi.single j 1)) x (Pi.single i 1)) /
      graphConormal (fderiv ℝ ψ x) ξ

theorem graphFundamentalMatrix_eq {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (ξ : (ι → ℝ) × ℝ) :
    graphFundamentalMatrix ψ x ξ = (graphConormal (fderiv ℝ ψ x) ξ)⁻¹ • coordinateHessian ψ x := by
  have hp : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  ext i j
  change graphConormal (fderiv ℝ ψ x)
    (fderiv ℝ (fun y => graphTangent (fderiv ℝ ψ y) (Pi.single j 1)) x (Pi.single i 1)) /
      graphConormal (fderiv ℝ ψ x) ξ =
      (graphConormal (fderiv ℝ ψ x) ξ)⁻¹ * coordinateHessian ψ x i j
  rw [fderiv_graphTangent_field hp]
  simp [coordinateHessian, div_eq_mul_inv, mul_comm]

theorem graphAffineNormal_volumeForms {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (hA : IsUnit (coordinateHessian ψ x).det) :
    (graphFrameMatrix (fderiv ℝ ψ x) (graphAffineNormal ψ x)).det =
      Real.sqrt |(graphFundamentalMatrix ψ x (graphAffineNormal ψ x)).det| := by
  rw [graphFrameMatrix_det, graphFundamentalMatrix_eq (hψ.of_le (by norm_num))]
  exact graphAffineNormal_volume hA

end YAND
