import YAND

open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace NormalExistenceValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem appendixA10 [Nonempty ι]
    (M : Type*) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] :
    YAND.Paper.AffineNormalExistenceClaim ι M :=
  YAND.Paper.affine_normal_exists

theorem twoLocalChoices
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (hX : ContDiffOn ℝ 2 X U) (hη : YAND.IsParametricBlaschkeFieldOn X U η) :
    YAND.IsUnorientedBlaschkeFieldOn X U η ∧
    YAND.IsUnorientedBlaschkeFieldOn X U (fun x => -η x) ∧
    ¬Set.EqOn η (fun x => -η x) U ∧
    ∀ ξ, YAND.IsUnorientedBlaschkeFieldOn X U ξ →
      Set.EqOn ξ η U ∨ Set.EqOn ξ (fun x => -η x) U := by
  refine ⟨hη.unoriented, hη.unoriented.neg, ?_, ?_⟩
  · intro he
    obtain ⟨x, hx⟩ := hne
    exact hη.ne_neg_at hx (he hx)
  · intro ξ hξ
    exact YAND.unorientedBlaschke_eq_or_neg hξ hη hU hconn hX

theorem oppositeVolumeAndSameTransversalConnection
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) :
    (YAND.transversalFrameMatrix (fderiv ℝ X x) t.neg.vector).det =
      -(YAND.transversalFrameMatrix (fderiv ℝ X x) t.vector).det ∧
    YAND.parametricFundamentalMatrix t.neg = -YAND.parametricFundamentalMatrix t ∧
    ∀ u, YAND.transversalConnectionAt t.neg (fun y => -ξ y) u = YAND.transversalConnectionAt t ξ u := by
  refine ⟨?_, YAND.parametricFundamentalMatrix_neg t, YAND.transversalConnectionAt_neg t ξ⟩
  rw [YAND.AffineTransversal.neg_vector, YAND.transversalFrameMatrix_det_neg]

theorem disconnectedNonzeroFunctionHasBothSigns :
    ContinuousOn (fun x : ℝ => x) {x | x ≠ 0} ∧
    (∀ x ∈ {x : ℝ | x ≠ 0}, x ≠ 0) ∧
    ¬((∀ x ∈ {x : ℝ | x ≠ 0}, 0 < x) ∨ (∀ x ∈ {x : ℝ | x ≠ 0}, x < 0)) := by
  refine ⟨continuous_id.continuousOn, fun _ hx => hx, ?_⟩
  rintro (hp | hn)
  · have h := hp (-1) (by norm_num)
    norm_num at h
  · have h := hn 1 (by norm_num)
    norm_num at h

theorem genuineVolumeConditionInAllCharts
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    {X ξ : M → ((ι ⊕ Unit) → ℝ)} :
    YAND.Paper.NormalizedFieldInCharts X ξ ↔ YAND.IsManifoldBlaschkeField X ξ :=
  YAND.Paper.normalizedFieldInCharts_iff

theorem appendixA11 [Nonempty ι]
    (M : Type*) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] :
    YAND.Paper.AffineDataCovarianceClaim ι M :=
  YAND.Paper.affine_data_covariance

end NormalExistenceValidation

#print axioms NormalExistenceValidation.appendixA10
#print axioms NormalExistenceValidation.twoLocalChoices
#print axioms NormalExistenceValidation.oppositeVolumeAndSameTransversalConnection
#print axioms NormalExistenceValidation.disconnectedNonzeroFunctionHasBothSigns
#print axioms NormalExistenceValidation.genuineVolumeConditionInAllCharts
#print axioms NormalExistenceValidation.appendixA11
