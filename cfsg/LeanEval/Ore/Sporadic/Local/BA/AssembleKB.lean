module

public import LeanEval.Ore.Sporadic.Local.BA.Assemble
public import LeanEval.Ore.Sporadic.MHmat.Elem

/-!
# B re-plan E1: every element of `KB = 2^{1+22}.Co2` is a commutator, from per-class data for ALL Co2 classes

Like `B_two_elements`, but without the 2-power restriction: `θ : KB → Co2` is onto with kernel `E`, and every
`θ h` is conjugate to a class representative `rep i`; for each class `i`, a word `c_i = [x_i, y_i]` in the
generators of `xdataB'` with `θ c_i ~ rep i` and `c_i · E ⊆ commutatorSet B`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Sporadic.Local.XCalc
  CFSG.LeanEval.Ore.Sporadic.Local

/-- **E1.** Every element of `KB` is a commutator of `B`, given per-class data for all `60` classes of `Co2`. -/
theorem hKB_of_classes (C : Co2Inputs) (x y : Fin 60 → SW 2)
    (hconj : ∀ i, ∃ h : xdataB'.eval (XData.wordC (x i) (y i)) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (C.rep i))
    (hcls : ∀ i, ∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC (x i) (y i)) * v ∈
      commutatorSet NativeSporadic.B) :
    ∀ g : CFSG.Monster.B.KB, (g : NativeSporadic.B) ∈ commutatorSet NativeSporadic.B := by
  refine elem_mem_commutatorSet CFSG.Monster.B.KB xdataB'.E E_le_H theta theta_surjective
    theta_eq_one (fun i => ⟨xdataB'.eval (XData.wordC (x i) (y i)), eval_mem _⟩)
    (fun i v hv => hcls i v hv) ?_
  intro h
  obtain ⟨i, hi⟩ := C.cover (theta h)
  obtain ⟨hm, hc⟩ := hconj i
  exact ⟨i, hc.trans hi⟩

end CFSG.LeanEval.Ore.Sporadic.Local.BA
