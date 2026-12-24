import YAND.AffineGeometry.EuclideanFundamental
import YAND.AffineGeometry.PositiveMetricSpectrum
import Mathlib.Algebra.Order.Star.Real

open Module
open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate dot products are the standard Euclidean inner product, not the Pi sup norm. -/
theorem euclidean_coordinate_inner {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

theorem euclideanTangentGram_eq_mul
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) :
    (LinearMap.toMatrix' L.toLinearMap).conjTranspose * LinearMap.toMatrix' L.toLinearMap =
      euclideanTangentGram L := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  rfl

theorem euclideanTangentGram_posDef
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (hi : Function.Injective L) :
    (euclideanTangentGram L).PosDef := by
  rw [← euclideanTangentGram_eq_mul]
  apply Matrix.PosDef.conjTranspose_mul_self
  intro u v huv
  apply hi
  simp only [LinearMap.toMatrix'_mulVec] at huv
  exact huv

theorem euclideanTangentGram_bilinear
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (u v : ι → ℝ) :
    u ⬝ᵥ (euclideanTangentGram L *ᵥ v) = L u ⬝ᵥ L v := by
  rw [← euclideanTangentGram_eq_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, LinearMap.toMatrix'_mulVec]
  rfl

theorem euclideanGaussKronecker_principal_curvatures
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (hi : Function.Injective (fderiv ℝ X x)) (ν : (ι ⊕ Unit) → ℝ)
    (hII : (euclideanSecondFundamentalMatrix X x ν).PosDef) :
    ∃ b : Basis (Fin (Fintype.card ι)) ℝ (ι → ℝ),
    ∃ k : Fin (Fintype.card ι) → ℝ,
      (∀ i, 0 < k i) ∧
      (∀ i, ((euclideanTangentGram (fderiv ℝ X x))⁻¹ *
        euclideanSecondFundamentalMatrix X x ν) *ᵥ b i = k i • b i) ∧
      (∀ i j, fderiv ℝ X x (b i) ⬝ᵥ fderiv ℝ X x (b j) = if i = j then 1 else 0) ∧
      euclideanGaussKronecker X x ν = ∏ i, k i := by
  obtain ⟨b, k, hk, he, ho, hd⟩ := positive_generalized_spectral_basis
    (euclideanTangentGram_posDef (fderiv ℝ X x) hi) hII
  refine ⟨b, k, hk, he, ?_, hd⟩
  intro i j
  rw [← euclideanTangentGram_bilinear]
  exact ho i j

end YAND
