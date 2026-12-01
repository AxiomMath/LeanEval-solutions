module

public import LeanEval.Ore.Sporadic.Fi24D.Main

/-!
# Fi24-D: export of the class data for the Monster pieces

* `Fi24D.rep_cover`: every element of `Fi24' ≤ GL(781, F₃)` (`J`) is conjugate to one of the 108
  representatives `rep i` (`i : Fin 108`): `∀ g : J, ∃ i x, x * g * x⁻¹ = rep i`.
  It flows through the open inputs of Fi24-D (`fi23_class_data`, `fusion_hk`, `cent_nomeet`,
  `rep_nonconj_open`).
* `Fi24D.rep_eq_wordElt : rep i = wordElt (word i)`: `word i` is a word in the 26 chain letters
  (`2j ↦ gs j`, `2j+1 ↦ (gs j)⁻¹`, `wordElt w = (w.map (pairG gs)).prod`), where `gs 0 = a`, `gs 1 = b`
  and `gs j = slpG genG chainWords j` (`Fi24.gs_zero`, `Fi24.gs_one`, `Fi24.gs`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- class cover from the class-size count -/
theorem exists_conj_of_classes {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    (r : ι → G) (c : ι → ℕ) (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hc : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hsum : Nat.card G ≤ ∑ i, Nat.card G / c i) : ∀ g : G, ∃ i, IsConj (r i) g := by
  classical
  have := Fintype.ofFinite G
  let U : Finset G := Finset.univ.biUnion fun i => Finset.univ.filter (fun x => IsConj (r i) x)
  have hcls : ∀ i, Nat.card G / c i ≤ (Finset.univ.filter (fun x => IsConj (r i) x)).card := by
    intro i
    refine (card_div_le_card_conj_class (r i) (c i) (hc i)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i => Finset.univ.filter (fun x => IsConj (r i) x)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hne i j hij (hi.trans hj.symm)
  have hcard : Nat.card G ≤ U.card := by
    calc Nat.card G ≤ ∑ i, Nat.card G / c i := hsum
      _ ≤ ∑ i, (Finset.univ.filter (fun x => IsConj (r i) x)).card := Finset.sum_le_sum fun i _ => hcls i
      _ = U.card := (Finset.card_biUnion hdisj).symm
  have hU : U = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card]
    exact le_antisymm (by rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _) hcard
  intro g
  have hg : g ∈ U := hU ▸ Finset.mem_univ g
  simpa [U] using hg

/-- Every element of `J` is conjugate to one of the 108 class representatives. -/
theorem rep_cover_isConj : ∀ g : J, ∃ i : Fin 108, IsConj (rep i) g := by
  refine exists_conj_of_classes (G := J) rep cenT rep_nonconj cent_le ?_
  rw [card_J]
  exact sum_ok

/-- **Class cover of `Fi24'` by the 108 representatives.** -/
theorem rep_cover : ∀ g : J, ∃ (i : Fin 108) (x : J), x * g * x⁻¹ = rep i := by
  intro g
  obtain ⟨i, hi⟩ := rep_cover_isConj g
  obtain ⟨x, hx⟩ := isConj_iff.1 hi.symm
  exact ⟨i, x, hx⟩

/-- the representative as an explicit word in the chain letters -/
theorem rep_eq_wordElt (i : Fin 108) : rep i = wordElt (word i) := rfl

end CFSG.LeanEval.Ore.Fi24D
