import YAND

namespace ExactValidation

theorem exactDecrease (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.ExactDecreaseClaim E := YAND.Paper.exact_decrease E

theorem exactPLRate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.ExactPLRateClaim E := YAND.Paper.exact_pl_rate E

theorem exactComparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.ExactComparisonClaim E := YAND.Paper.exact_comparison E

theorem quadraticRayMin (x : ℝ) :
    YAND.ExactRayStep (fun z : ℝ => ‖z‖ ^ 2) x (-x) 1 := by
  refine ⟨by norm_num, ?_⟩
  intro b _
  change ‖x + (1 : ℝ) • (-x)‖ ^ 2 ≤ ‖x + b • (-x)‖ ^ 2
  simpa using sq_nonneg ‖x + b • (-x)‖

/-- A genuine exact-search run reaches the quadratic minimizer in one step. -/
theorem quadraticRun : YAND.NormalizedExactRun (fun z : ℝ => ‖z‖ ^ 2)
    (fun z : ℝ => 2 * z) (fun k : ℕ => if k = 0 then 1 else 0) (fun _ => -1) 0 := by
  constructor
  · intro k hg
    have hk : k ≠ 0 := by intro he; subst k; norm_num at hg
    simp [hk]
  · intro k hg
    have hk : k = 0 := by by_contra he; simp [he] at hg
    subst k
    refine ⟨1, ?_, ?_⟩
    · simpa using quadraticRayMin 1
    · norm_num
  · intro k hg
    have hk : k = 0 := by by_contra he; simp [he] at hg
    subst k
    norm_num
  · intro k _
    norm_num

theorem quadraticEndpoint :
    (2 : ℝ) / (2 * (1 + 0 ^ 2)) = 1 ∧
    (fun z : ℝ => ‖z‖ ^ 2) ((fun k : ℕ => if k = 0 then 1 else 0) 1) = 0 := by
  norm_num

theorem uncappedComparison :
    (1 : ℝ) / (1 * (1 + 0 ^ 2)) =
      2 * (2 * 1 * YAND.armijoConstant 1 (1 / 2) 1 0 1) := by
  norm_num [YAND.armijoConstant]

theorem cappedComparison :
    ((1 : ℝ) / (1 * (1 + 0 ^ 2))) /
      (2 * 1 * YAND.armijoConstant 1 (1 / 2) (1 / 4) 0 1) = 4 := by
  norm_num [YAND.armijoConstant]

/-- The identity objective on the open positive ray has an unattained infimum. -/
theorem unattainedRay (scale : ℝ) (hs : 0 < scale) :
    {a : ℝ | YAND.ExactLineSearchStep id 0 (scale • (1 : ℝ)) a} = ∅ := by
  rw [YAND.Paper.exact_rescaling_argmin id 0 1 hs]
  have hempty : {a : ℝ | YAND.ExactLineSearchStep id 0 (1 : ℝ) a} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    change YAND.ExactLineSearchStep id 0 (1 : ℝ) a at ha
    obtain ⟨hpos, hmin⟩ := ha
    have hle := hmin (show a / 2 ∈ Set.Ioi (0 : ℝ) from half_pos hpos)
    change 0 + a * 1 ≤ 0 + (a / 2) * 1 at hle
    linarith
  simp only [hempty, Set.image_empty]

/-- Every positive step minimizes a constant objective, for any direction. -/
theorem tiedRay (d : ℝ) :
    {a : ℝ | YAND.ExactLineSearchStep (fun _ : ℝ => 0) 0 d a} = Set.Ioi 0 := by
  ext a
  change (0 < a ∧ IsMinOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0) a) ↔ 0 < a
  simp only [isMinOn_const, and_true]

end ExactValidation

#print axioms ExactValidation.exactDecrease
#print axioms ExactValidation.exactPLRate
#print axioms ExactValidation.exactComparison
#print axioms ExactValidation.quadraticRayMin
#print axioms ExactValidation.quadraticRun
#print axioms ExactValidation.quadraticEndpoint
#print axioms ExactValidation.uncappedComparison
#print axioms ExactValidation.cappedComparison
#print axioms ExactValidation.unattainedRay
#print axioms ExactValidation.tiedRay
#print axioms YAND.Paper.exact_rescaling_argmin
