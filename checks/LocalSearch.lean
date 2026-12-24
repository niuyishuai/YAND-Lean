import YAND
open Module InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace LocalSearchValidation
set_option maxSynthPendingDepth 10
open YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem unitArmijo : Paper.LocalUnitArmijoClaim ι E :=
  Paper.local_unit_armijo ι E

theorem unitStrongWolfe : Paper.LocalUnitStrongWolfeClaim ι E :=
  Paper.local_unit_strongWolfe ι E

theorem actualEnergy (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hf : ContDiffAt ℝ 2 f x)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x u u) :
    ⟪hessianOperator f x (scaledAffineDirection f hdim x), scaledAffineDirection f hdim x⟫_ℝ =
      ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ +
      ⟪hessianOperator f x (scaledAffineDirection f hdim x - newtonDirection f x),
        scaledAffineDirection f hdim x - newtonDirection f x⟫_ℝ := by
  let Q := positiveOperatorEquiv (hessianOperator f x)
    (by simpa only [hessianOperator_inner] using hpos)
  exact scaledAffineDirection_energy f x hdim hf Q rfl

theorem stationaryUnitSearch (f : E → ℝ) (z : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : gradient f z = 0)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 < c2) (hc2 : c2 < 1) :
    StrongWolfe f (gradient f) z (scaledAffineDirection f hdim z) 1 c1 c2 := by
  rw [scaledAffineDirection_of_stationary f hdim z hg]
  refine ⟨⟨by norm_num, hc1, hc12.trans hc2, ?_⟩, hc12, hc2, ?_⟩ <;> simp

#print axioms unitArmijo
#print axioms unitStrongWolfe
#print axioms actualEnergy
#print axioms stationaryUnitSearch
end LocalSearchValidation
