module

public import LeanEval.Ore.Sporadic.Fi24D.Export

/-!
# Fi24-D: the centraliser bounds are equalities

`cent_eq`: `|C_J(rep i)| = cenT i`.  The class sizes `|J|/|C_J(rep i)| ≥ |J|/cenT i` sum to at most `|J|` (disjoint
classes) while the tabulated `|J|/cenT i` sum to at least `|J|`, forcing equality termwise.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Every tabulated centraliser order `cenT i` divides the group order `N24`. -/
theorem cenT_dvd : ∀ i : Fin 108, cenT i ∣ N24 := by decide +kernel

/-- Every tabulated centraliser order is positive. -/
theorem cenT_pos : ∀ i : Fin 108, 0 < cenT i := by decide +kernel

/-- The centraliser of the representative `rep i` has exactly the tabulated order `cenT i`. -/
theorem cent_eq (i : Fin 108) : Nat.card (Subgroup.centralizer {rep i}) = cenT i := by
  classical
  have := Fintype.ofFinite J
  have hN : Nat.card J = N24 := card_J
  set s : Fin 108 → ℕ := fun i => Nat.card {x : J // IsConj (rep i) x} with hs
  have hlow : ∀ i, N24 / cenT i ≤ s i := fun i => by
    have := card_div_le_card_conj_class (rep i) (cenT i) (cent_le i)
    rwa [hN] at this
  have hup : ∑ i, s i ≤ N24 := by
    have hdisj : ((Finset.univ : Finset (Fin 108)) : Set (Fin 108)).PairwiseDisjoint
        (fun i => Finset.univ.filter (fun x : J => IsConj (rep i) x)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact rep_nonconj i j hij (hi.trans hj.symm)
    have hsi : ∀ i, s i = (Finset.univ.filter (fun x : J => IsConj (rep i) x)).card := fun i => by
      rw [hs]; simp only
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc ∑ i, s i = ∑ i, (Finset.univ.filter (fun x : J => IsConj (rep i) x)).card :=
          Finset.sum_congr rfl fun i _ => hsi i
      _ = (Finset.univ.biUnion fun i => Finset.univ.filter (fun x : J => IsConj (rep i) x)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card J := Finset.card_le_univ _
      _ = N24 := by rw [← Nat.card_eq_fintype_card, hN]
  have heq : ∑ i, N24 / cenT i = ∑ i, s i :=
    le_antisymm (Finset.sum_le_sum fun i _ => hlow i) (hup.trans sum_ok)
  have hi : N24 / cenT i = s i :=
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => N24 / cenT j) (g := s)
      (fun j _ => hlow j)).1 heq i (Finset.mem_univ i)
  have hcls : s i * Nat.card (Subgroup.centralizer {rep i}) = N24 := by
    have h1 := card_class_mul (rep i)
    have hs' : Nat.card (Subgroup.centralizer {rep i}) = Nat.card {x : J // x * rep i = rep i * x} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [Subgroup.mem_centralizer_iff]; simp [eq_comm])
    rw [hs']
    show Nat.card {x : J // IsConj (rep i) x} * _ = _
    rw [h1, hN]
  have hpos : 0 < s i := by
    rcases Nat.eq_zero_or_pos (s i) with h | h
    · have hNpos : 0 < N24 := hN ▸ Nat.card_pos
      rw [h, zero_mul] at hcls; omega
    · exact h
  have : s i * Nat.card (Subgroup.centralizer {rep i}) = s i * cenT i := by
    rw [hcls, ← hi]; exact (Nat.div_mul_cancel (cenT_dvd i)).symm
  exact Nat.eq_of_mul_eq_mul_left hpos this

end CFSG.LeanEval.Ore.Fi24D
