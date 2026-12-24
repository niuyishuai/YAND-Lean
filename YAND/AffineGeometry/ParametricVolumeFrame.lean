import YAND.AffineGeometry.GraphNormal
import YAND.AffineGeometry.TransversalFrame
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate matrix with columns `L e_i` followed by the actual transversal. -/
def transversalFrameMatrix (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (ξ : (ι ⊕ Unit) → ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.of (fun i j => Sum.elim (fun k => L (Pi.single k 1) i) (fun _ => ξ i) j)

theorem transversalFrameMatrix_mulVec (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (ξ w : (ι ⊕ Unit) → ℝ) :
    transversalFrameMatrix L ξ *ᵥ w =
      L (fun i => w (Sum.inl i)) + w (Sum.inr ()) • ξ := by
  ext i
  have hl := coordinateCovector_apply ((ContinuousLinearMap.proj i).comp L)
    (fun k => w (Sum.inl k))
  change L (fun k => w (Sum.inl k)) i =
    ∑ k, w (Sum.inl k) * L (Pi.single k 1) i at hl
  simp only [Matrix.mulVec, dotProduct, transversalFrameMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hl]
  simp only [mul_comm]

/-- The column-operation matrix for changing the transversal to `a ξ + L Z`. -/
def transversalChangeMatrix (a : ℝ) (Z : ι → ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 (Matrix.of (fun i (_ : Unit) => Z i)) 0
    (Matrix.of (fun (_ _ : Unit) => a))

theorem transversalChangeMatrix_det (a : ℝ) (Z : ι → ℝ) :
    (transversalChangeMatrix a Z).det = a := by
  rw [transversalChangeMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, Matrix.det_eq_elem_of_subsingleton _ ()]
  rfl

theorem transversalFrameMatrix_change (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (ξ : (ι ⊕ Unit) → ℝ) (a : ℝ) (Z : ι → ℝ) :
    transversalFrameMatrix L (a • ξ + L Z) =
      transversalFrameMatrix L ξ * transversalChangeMatrix a Z := by
  ext i j
  change transversalFrameMatrix L (a • ξ + L Z) i j =
    (transversalFrameMatrix L ξ *ᵥ (fun k => transversalChangeMatrix a Z k j)) i
  rw [transversalFrameMatrix_mulVec]
  cases j with
  | inl j =>
    simp [transversalFrameMatrix, transversalChangeMatrix, Matrix.one_apply, eq_comm]
    apply congrArg (fun v => L v i)
    funext k
    simp [Pi.single_apply, eq_comm]
  | inr j =>
    cases j
    simp [transversalFrameMatrix, transversalChangeMatrix, add_comm]

theorem transversalFrameMatrix_det_change (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (ξ : (ι ⊕ Unit) → ℝ) (a : ℝ) (Z : ι → ℝ) :
    (transversalFrameMatrix L (a • ξ + L Z)).det =
      a * (transversalFrameMatrix L ξ).det := by
  rw [transversalFrameMatrix_change, Matrix.det_mul, transversalChangeMatrix_det, mul_comm]

theorem transversalFrameMatrix_det_isUnit (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (t : AffineTransversal L) : IsUnit (transversalFrameMatrix L t.vector).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).1
  apply Matrix.mulVec_injective_iff_isUnit.1
  intro u v h
  rw [transversalFrameMatrix_mulVec, transversalFrameMatrix_mulVec] at h
  change transversalMap L t.vector ((fun i => u (Sum.inl i)), u (Sum.inr ())) =
    transversalMap L t.vector ((fun i => v (Sum.inl i)), v (Sum.inr ())) at h
  have hp := t.bijective.1 h
  ext i
  cases i with
  | inl i => exact congrFun (congrArg Prod.fst hp) i
  | inr i => cases i; exact congrArg Prod.snd hp

end YAND
