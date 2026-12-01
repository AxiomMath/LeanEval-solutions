module

public import LeanEval.Ore.Sporadic.HND.Inputs2
public import LeanEval.Ore.Sporadic.HND.OrderRw
public import LeanEval.Ore.Sporadic.HND.Twins
public import LeanEval.Ore.Sporadic.ClassPartition

/-!
# HN: assembly of `commutatorSet PH = univ` from the 54-class data
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls

theorem rep_mem_commutatorSet (B : HNInputs) (i : Fin 54) : repP i ∈ commutatorSet PH := by
  by_cases h : fixTab i = 0
  · exact B.hcomm0 i h
  · exact comm_fusion i (Nat.pos_of_ne_zero h)

theorem cent_rep (B : HNInputs) (i : Fin 54) :
    Nat.card (Subgroup.centralizer {repP i}) ≤ cTab i := by
  by_cases h : fixTab i = 0
  · exact B.hcent0 i h
  · exact cent_fusion i (Nat.pos_of_ne_zero h)

set_option maxRecDepth 100000 in
theorem rep_noconj (B : HNInputs) (i j : Fin 54) (hij : i ≠ j) : ¬ IsConj (repP i) (repP j) := by
  by_cases ho : ordTab i = ordTab j
  · by_cases hf : fixTab i = fixTab j
    · by_cases hs : solvedPair i j = false
      · exact B.hnc i j hij ho hf hs
      · have hs' : solvedPair i j = true := by simpa using hs
        have key : ∀ i j : Fin 54, (i = 8 ∧ j = 12) ∨ (i = 21 ∧ j = 25) ∨ (i = 50 ∧ j = 51) ∨
            (i = 36 ∧ j = 37) → ¬ IsConj (repP i) (repP j) := by
          rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact nc_5a5e
          · exact nc_10b10f
          · exact nc_35a35b
          · exact nc_19a19b (cent_rep B 36)
        have hcases : ∀ i j : Fin 54, solvedPair i j = true → ((i = 8 ∧ j = 12) ∨ (i = 21 ∧ j = 25) ∨
            (i = 50 ∧ j = 51) ∨ (i = 36 ∧ j = 37)) ∨ ((j = 8 ∧ i = 12) ∨ (j = 21 ∧ i = 25) ∨
            (j = 50 ∧ i = 51) ∨ (j = 36 ∧ i = 37)) := by decide +kernel
        rcases hcases i j hs' with h | h
        · exact key i j h
        · exact fun hc => key j i h hc.symm
    · intro h
      exact hf ((hfix_all i).symm.trans ((card_fix_eq_of_isConj h).trans (hfix_all j)))
  · intro h
    exact ho ((ord_rw i rfl).symm.trans ((orderOf_eq_of_isConj h).trans (ord_rw j rfl)))

theorem hsum_numeric : Nat.card PH ≤ ∑ i, Nat.card PH / cTab i := by
  rw [card_PH']
  decide +kernel

theorem commutatorSet_PH_of (B : HNInputs) : commutatorSet PH = Set.univ :=
  commutatorSet_eq_univ_of_classes repP cTab (rep_mem_commutatorSet B) (rep_noconj B)
    (cent_rep B) hsum_numeric

/-- **HN**: Ore for the permutation model, from the inputs. -/
theorem commutatorSet_PH : commutatorSet PH = Set.univ :=
  commutatorSet_PH_of hn_inputs

end CFSG.LeanEval.Ore.HND
