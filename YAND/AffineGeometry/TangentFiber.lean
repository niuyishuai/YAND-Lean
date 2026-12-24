import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open scoped Manifold
namespace YAND
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A compatible auxiliary norm for the finite-dimensional fibre. It is only activated locally;
the induced geometric structures below are characterized without using this norm. -/
@[instance_reducible]
noncomputable def tangentFiberNormedAddCommGroup (p : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) p) :=
  inferInstanceAs (NormedAddCommGroup E)

attribute [local instance] tangentFiberNormedAddCommGroup

@[instance_reducible]
noncomputable def tangentFiberNormedSpace (p : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  inferInstanceAs (NormedSpace ℝ E)

end YAND
