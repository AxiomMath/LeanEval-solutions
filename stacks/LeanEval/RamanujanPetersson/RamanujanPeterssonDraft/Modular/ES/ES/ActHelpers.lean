module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Action

set_option maxSynthPendingDepth 3

/-!
# Small lemmas on `algAct`
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

theorem algAct_neg (ξ : HeckeAlg) : algAct (-ξ) = -algAct ξ := by
  unfold algAct
  simp [MonoidAlgebra.coeff_neg, Finsupp.support_neg, Finset.sum_neg_distrib]

theorem algAct_sum {ι : Type*} (s : Finset ι) (f : ι → HeckeAlg) :
    algAct (∑ i ∈ s, f i) = ∑ i ∈ s, algAct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algAct_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algAct_add, ih]

end RamanujanPetersson
