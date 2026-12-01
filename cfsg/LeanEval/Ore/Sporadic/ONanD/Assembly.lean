module

public import LeanEval.Ore.Sporadic.ONanD.Model
public import LeanEval.Ore.Sporadic.ONanD.Data
public import LeanEval.Ore.Sporadic.ONanD.Inputs
public import LeanEval.Ore.Sporadic.ONanD.OrderE
public import LeanEval.Ore.Sporadic.ONanD.FixRep

/-!
# O'Nan: assembly of `commutatorSet J = univ` from the class data
-/

public section

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

theorem sum_fin_list (l : List ℕ) :
    ∑ j : Fin l.length, 3753792 / l[j] = (l.map (3753792 / ·)).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- numeric condition of the fusion bound (checked by the kernel) -/
theorem fusion_numeric : ∀ i : Fin 30, i ≠ 0 → noFix i = false →
    0 < (((hcL i).map (3753792 / ·)).sum) ∧
      fixTab i * 3753792 ≤ cTab i * ((hcL i).map (3753792 / ·)).sum := by
  decide +kernel

theorem cent_fusion (i : Fin 30) (hi0 : i ≠ 0) (hi : noFix i = false) :
    Nat.card (Subgroup.centralizer {rep i}) ≤ cTab i := by
  obtain ⟨k, hne, hc, hk⟩ := hcert i hi0 hi
  have hnum := fusion_numeric i hi0 hi
  have hcard := card_H
  refine CFSG.LeanEval.Ore.card_centralizer_le H (rep i) k (fun j => (hcL i)[j]) hk hne hc
    line0 rfl (fixTab i) (cTab i) (fix_rep_eq i).le ?_ ?_
  · rw [hcard, sum_fin_list]; exact hnum.1
  · rw [hcard, sum_fin_list]; exact hnum.2

theorem cent_rep (i : Fin 30) : Nat.card (Subgroup.centralizer {rep i}) ≤ cTab i := by
  by_cases h0 : i = 0
  · subst h0
    have : cTab 0 = Nat.card J := by rw [card_J']; simp [cTab]
    rw [this]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
  · cases hnf : noFix i
    · exact cent_fusion i h0 hnf
    · exact cent_nofix i hnf

theorem hsum_numeric : Nat.card J ≤ ∑ i, Nat.card J / cTab i := by
  rw [card_J']
  decide +kernel

theorem rep_noconj (i j : Fin 30) (hij : i ≠ j) : ¬ IsConj (rep i) (rep j) := by
  by_cases ho : ordTab i = ordTab j
  · by_cases hf : fixTab i = fixTab j
    · exact noconj_twin i j hij ho hf
    · intro h
      exact hf ((fix_rep_eq i).symm.trans ((card_fix_eq_of_isConj h).trans (fix_rep_eq j)))
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    have h1 : orderOf (c * rep i * c⁻¹) = orderOf (rep i) := orderOf_conj_eq (rep i) c
    rw [hc] at h1
    exact ho ((order_rep i).symm.trans (h1.symm.trans (order_rep j)))

theorem commutatorSet_J : commutatorSet J = Set.univ :=
  CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_classes rep cTab rep_comm rep_noconj cent_rep hsum_numeric

end CFSG.LeanEval.Ore.ONanD
