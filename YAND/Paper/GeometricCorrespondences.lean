import YAND.Paper.GeometricCorrespondencesClaim
import YAND.AffineGeometry.AffineSliceTransport

open Set Submodule
open scoped InnerProductSpace ContDiff
namespace YAND.Paper

theorem geometric_correspondences (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    GeometricCorrespondencesClaim E := by
  intro B b x φ F f y g q hφ
  have surj : Function.Surjective F := fun v => ⟨B.symm (v - b), by simp [F]⟩
  obtain ⟨hgrad, hess⟩ := affinePullback_derivatives B b x hφ
  have h (w : E) : ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ := by
    change ⟪gradient f x, w⟫_ℝ = _
    rw [show gradient f x = B.toContinuousLinearMap.adjoint q from hgrad]
    exact B.toContinuousLinearMap.adjoint_inner_left w q
  refine ⟨surj.image_preimage {v | φ v = φ y}, surj.image_preimage {v | φ v ≤ φ y},
    hgrad, hess, affinePairing_regular_iff B h, ?_⟩
  intro hg
  let A := affineTangentEquiv B h
  have hb (u : gradientTangentSpace g) :
      gradientTangentHessian f x g u u = gradientTangentHessian φ y q (A u) (A u) := hess u u
  constructor
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (A ⟨u, hu⟩).property
    · intro hv
      let w : gradientTangentSpace q := ⟨v, hv⟩
      exact ⟨(A.symm w : gradientTangentSpace g).val, (A.symm w).property,
        congrArg Subtype.val (A.apply_symm_apply w)⟩
  constructor
  · constructor
    · intro hp v hv
      obtain ⟨u, rfl⟩ := A.surjective v
      rw [← hb]
      exact hp u (fun e => hv (by simp [e]))
    · intro hp u hu
      rw [hb]
      exact hp _ (fun e => hu (A.injective (e.trans A.map_zero.symm)))
  · intro C
    refine ⟨?_, affineSlice_centroids B b x φ h hg C⟩
    have he : ambientSublevelSlice f x g C = F ⁻¹' ambientSublevelSlice φ y q C := by
      ext u
      change (⟪g, u - x⟫_ℝ = C ∧ f u ≤ f x) ↔
        (⟪q, (B u + b) - (B x + b)⟫_ℝ = C ∧ f u ≤ f x)
      rw [h, map_sub, add_sub_add_right_eq_sub]
    rw [he, surj.image_preimage]

end YAND.Paper
