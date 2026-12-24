import YAND.Core.Rescaling

/-! Lemma 9.5, obtained from the
positive-ray theorem. -/

namespace YAND.Paper

theorem exact_rescaling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x d : E) (a scale : ℝ) (_hd : d ≠ 0) (hs : 0 < scale) :
    ((0 < a ∧ ∀ b : ℝ, 0 < b → f (x + a • d) ≤ f (x + b • d)) ↔
      (0 < a / scale ∧ ∀ b : ℝ, 0 < b →
        f (x + (a / scale) • (scale • d)) ≤ f (x + b • (scale • d)))) ∧
      x + (a / scale) • (scale • d) = x + a • d := by
  exact ⟨(exactLineSearchStep_rescale_iff hs).symm, rescaled_step x d a hs.ne'⟩

/-- Division by a positive scale maps the entire set of minimizing steps onto
the minimizing steps of the scaled ray. -/
theorem exact_rescaling_argmin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x d : E) {scale : ℝ} (hs : 0 < scale) :
    {b : ℝ | ExactLineSearchStep f x (scale • d) b} =
      (fun a : ℝ => a / scale) '' {a : ℝ | ExactLineSearchStep f x d a} := by
  ext b
  change ExactLineSearchStep f x (scale • d) b ↔
    ∃ a : ℝ, ExactLineSearchStep f x d a ∧ a / scale = b
  constructor
  · intro hb
    have hcancel : b * scale / scale = b := by simp [hs.ne']
    refine ⟨b * scale, (exactLineSearchStep_rescale_iff hs).mp ?_, hcancel⟩
    rw [hcancel]
    exact hb
  · rintro ⟨a, ha, rfl⟩
    exact (exactLineSearchStep_rescale_iff hs).mpr ha

end YAND.Paper
