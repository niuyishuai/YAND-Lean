import YAND

namespace StrongValidation

theorem strongConvexRate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : YAND.Paper.ArmijoStrongConvexClaim E :=
  YAND.Paper.armijo_strong_convex E

theorem quadraticStrong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ 2 (fun x : E => ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  simpa using (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))




theorem rescale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x d : E) (a scale : ℝ) (hd : d ≠ 0) (hs : 0 < scale) :
    ((0 < a ∧ ∀ b : ℝ, 0 < b → f (x + a • d) ≤ f (x + b • d)) ↔
      (0 < a / scale ∧ ∀ b : ℝ, 0 < b →
        f (x + (a / scale) • (scale • d)) ≤ f (x + b • (scale • d)))) ∧
      x + (a / scale) • (scale • d) = x + a • d :=
  YAND.Paper.exact_rescaling f x d a scale hd hs

end StrongValidation

#print axioms StrongValidation.strongConvexRate
#print axioms StrongValidation.quadraticStrong
#print axioms StrongValidation.rescale
