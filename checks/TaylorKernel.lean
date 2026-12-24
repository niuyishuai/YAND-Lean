import YAND
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace TaylorKernelValidation

theorem jointC1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 3 f 0) (y : E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E => YAND.quadraticTaylorKernel f p.1 p.2) (0, y) :=
  YAND.contDiffAt_quadraticTaylorKernel_zero hf y

theorem scaleDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 3 f 0) (y : E) :
    HasDerivAt (fun s : ℝ => YAND.quadraticTaylorKernel f s y)
      ((1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 y y y) 0 :=
  YAND.quadraticTaylorKernel_hasDerivAt_scale_zero hf y

theorem bilinearIntegral (x : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..1, s * t) (1 / 2 : ℝ) x := by
  have hd := YAND.hasDerivAt_parametricIntegral (fun (s t : ℝ) => s * t)
    univ isOpen_univ 0 1 univ isOpen_univ (subset_univ _) x (mem_univ _) (by fun_prop)
  have he (t : ℝ) : deriv (fun s : ℝ => s * t) x = t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id x).mul_const t).deriv
  simp_rw [he] at hd
  norm_num at hd ⊢
  exact hd

theorem linearImplicitRoot :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, g x = x := by
  obtain ⟨g, hg, hroot, _⟩ := YAND.exists_contDiffOn_implicit_graph_of_deriv_neg
    (n := 1) (by norm_num) (U := Ioo (0 : ℝ) 1) isOpen_Ioo
    (F := fun p : ℝ × ℝ => p.1 - p.2) (a := 0) (b := 1) (by norm_num)
    (by fun_prop) (by intro x hx; fun_prop)
    (by
      intro x hx t ht
      have hd : HasDerivAt (fun s : ℝ => x - s) (-1) t := by
        convert (hasDerivAt_const t x).sub (hasDerivAt_id t) using 1
        · funext s; rfl
        · norm_num
      change deriv (fun s : ℝ => x - s) t < 0
      rw [hd.deriv]
      norm_num)
    (by intro x hx; simpa using hx.1)
    (by intro x hx; dsimp; linarith [hx.2])
  refine ⟨g, hg, ?_⟩
  intro x hx
  have hh := (hroot x hx).2
  dsimp at hh
  linarith

end TaylorKernelValidation
#print axioms TaylorKernelValidation.jointC1
#print axioms TaylorKernelValidation.scaleDerivative
#print axioms TaylorKernelValidation.bilinearIntegral
#print axioms TaylorKernelValidation.linearImplicitRoot
