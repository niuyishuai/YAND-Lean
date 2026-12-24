import YAND

/-! Independent check of the Armijo step and decrease theorem. -/

namespace ArmijoValidation

theorem lemma74 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.ArmijoLemmaClaim E := YAND.Paper.armijo_lemma E

open YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]




end ArmijoValidation

#print axioms ArmijoValidation.lemma74
