import YAND.AffineGeometry.ParametricVolume
import YAND.AffineGeometry.ParametricPatch
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean first fundamental matrix of the actual tangent injection. -/
noncomputable def euclideanTangentGram (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) : Matrix ι ι ℝ :=
  fun i j => L (Pi.single i 1) ⬝ᵥ L (Pi.single j 1)

/-- A unit normal gives a genuine transversal, with no auxiliary field supplied. -/
noncomputable def euclideanNormalTransversal
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (hi : Function.Injective L)
    (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ L u = 0) : AffineTransversal L :=
  AffineTransversal.ofCodimensionOne L hi ν (by
    rintro ⟨u, hu⟩
    have h := ho u
    rw [hu, hn] at h
    norm_num at h) (by simp)

omit [DecidableEq ι] in
theorem euclideanNormalTransversal_conormal
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (hi : Function.Injective L)
    (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ L u = 0)
    (w : (ι ⊕ Unit) → ℝ) :
    (euclideanNormalTransversal L hi ν hn ho).conormal w = ν ⬝ᵥ w := by
  let t := euclideanNormalTransversal L hi ν hn ho
  have h := congrArg (fun z => ν ⬝ᵥ z) (t.decomposition w)
  change ν ⬝ᵥ (L (t.tangentProjection w) + t.conormal w • ν) = ν ⬝ᵥ w at h
  simpa only [dotProduct_add, dotProduct_smul, ho, hn, zero_add, smul_eq_mul, mul_one] using h

theorem euclideanNormal_frame_gram
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ L u = 0) :
    (transversalFrameMatrix L ν).transpose * transversalFrameMatrix L ν =
      Matrix.fromBlocks (euclideanTangentGram L) 0 0 (1 : Matrix Unit Unit ℝ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      cases j
      change L (Pi.single i 1) ⬝ᵥ ν = 0
      rw [dotProduct_comm, ho]
  | inr i =>
    cases i
    cases j with
    | inl j => exact ho _
    | inr j =>
      cases j
      change ν ⬝ᵥ ν = 1
      exact hn

theorem euclideanNormal_frame_det_sq
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))
    (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ L u = 0) :
    (transversalFrameMatrix L ν).det ^ 2 = (euclideanTangentGram L).det := by
  have h := congrArg Matrix.det (euclideanNormal_frame_gram L ν hn ho)
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, pow_two] using h

theorem euclideanTangentGram_det_pos
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (hi : Function.Injective L)
    (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ L u = 0) :
    0 < (euclideanTangentGram L).det := by
  rw [← euclideanNormal_frame_det_sq L ν hn ho]
  exact sq_pos_of_ne_zero (transversalFrameMatrix_det_isUnit L
    (euclideanNormalTransversal L hi ν hn ho)).ne_zero

/-- The Euclidean second fundamental matrix, evaluated on the true second derivative. -/
noncomputable def euclideanSecondFundamentalMatrix
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) (ν : (ι ⊕ Unit) → ℝ) : Matrix ι ι ℝ :=
  fun i j => ν ⬝ᵥ (fderiv ℝ (fderiv ℝ X) x (Pi.single i 1) (Pi.single j 1))

theorem euclideanSecondFundamentalMatrix_eq
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (hi : Function.Injective (fderiv ℝ X x)) (ν : (ι ⊕ Unit) → ℝ)
    (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ fderiv ℝ X x u = 0) :
    parametricFundamentalMatrix (euclideanNormalTransversal (fderiv ℝ X x) hi ν hn ho) =
      euclideanSecondFundamentalMatrix X x ν := by
  ext i j
  exact euclideanNormalTransversal_conormal _ hi ν hn ho _

/-- The determinant of the Euclidean shape matrix in arbitrary tangent coordinates. -/
noncomputable def euclideanGaussKronecker
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) (ν : (ι ⊕ Unit) → ℝ) : ℝ :=
  ((euclideanTangentGram (fderiv ℝ X x))⁻¹ * euclideanSecondFundamentalMatrix X x ν).det

theorem euclideanGaussKronecker_eq
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) (ν : (ι ⊕ Unit) → ℝ) :
    euclideanGaussKronecker X x ν =
      (euclideanSecondFundamentalMatrix X x ν).det / (euclideanTangentGram (fderiv ℝ X x)).det := by
  simp [euclideanGaussKronecker, Matrix.det_mul, Matrix.det_nonsing_inv, div_eq_mul_inv, mul_comm]

theorem euclideanGaussKronecker_pos
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (hi : Function.Injective (fderiv ℝ X x)) (ν : (ι ⊕ Unit) → ℝ)
    (hn : ν ⬝ᵥ ν = 1) (ho : ∀ u, ν ⬝ᵥ fderiv ℝ X x u = 0)
    (hII : (euclideanSecondFundamentalMatrix X x ν).PosDef) :
    0 < euclideanGaussKronecker X x ν := by
  rw [euclideanGaussKronecker_eq]
  exact div_pos hII.det_pos (euclideanTangentGram_det_pos _ hi ν hn ho)

end YAND
