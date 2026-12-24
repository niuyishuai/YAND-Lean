import YAND.Core.LineSearch
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
A non-vacuous real quadratic instance of the general interfaces.
The objective is `f(t) = t²`, its actual gradient is `g(t) = 2t`, and the
step starts at `1` in direction `-1` with step size `1`.  It reaches the
stationary minimizer `0`; no assumption excludes stationary points globally.
This is an interface check, not a YAND-direction or convergence theorem.
-/

namespace YAND.Sanity

theorem quadratic_gradient :
    HasGradientFieldOn (fun t : ℝ => t ^ 2) (fun t => 2 * t) Set.univ := by
  intro x _
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).fun_mul (hasFDerivAt_id (𝕜 := ℝ) x)
  have hmap :
      x • ContinuousLinearMap.id ℝ ℝ + x • ContinuousLinearMap.id ℝ ℝ =
        innerSL ℝ (2 * x) := by
    ext
    simp [two_mul]
  simpa only [id_eq, hmap, pow_two] using h

theorem quadratic_descent :
    IsDescentDirection (fun t : ℝ => 2 * t) 1 (-1) := by
  norm_num [IsDescentDirection]

theorem quadratic_strongWolfe :
    StrongWolfe (fun t : ℝ => t ^ 2) (fun t => 2 * t)
      1 (-1) 1 (1 / 4) (1 / 2) := by
  norm_num [StrongWolfe, Armijo, smul_eq_mul]

theorem quadratic_wolfe :
    Wolfe (fun t : ℝ => t ^ 2) (fun t => 2 * t)
      1 (-1) 1 (1 / 4) (1 / 2) :=
  quadratic_strongWolfe.toWolfe quadratic_descent

/-- Exercise the strict-decrease bridge on the actual quadratic step. -/
theorem quadratic_step_decreases :
    (fun t : ℝ => t ^ 2) (1 + (1 : ℝ) • (-1 : ℝ)) <
      (fun t : ℝ => t ^ 2) 1 :=
  quadratic_strongWolfe.1.strict_decrease quadratic_descent

/-- The derivative binding, descent and strong-Wolfe assumptions coexist. -/
theorem interfaces_satisfiable :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ),
      HasGradientFieldOn f g Set.univ ∧
      IsDescentDirection g 1 (-1) ∧
      StrongWolfe f g 1 (-1) 1 (1 / 4) (1 / 2) :=
  ⟨(fun t => t ^ 2), (fun t => 2 * t),
    quadratic_gradient, quadratic_descent, quadratic_strongWolfe⟩

end YAND.Sanity

#print axioms YAND.Sanity.quadratic_gradient
#print axioms YAND.Sanity.quadratic_descent
#print axioms YAND.Sanity.quadratic_strongWolfe
#print axioms YAND.Sanity.quadratic_wolfe
#print axioms YAND.Sanity.quadratic_step_decreases
#print axioms YAND.Sanity.interfaces_satisfiable
