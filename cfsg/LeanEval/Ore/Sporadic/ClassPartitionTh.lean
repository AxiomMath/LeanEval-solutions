module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Class-partition criterion for Ore's conjecture

If `r i` (`i ∈ s`) are pairwise non-conjugate commutators with centraliser orders `≤ c i` and
`|G| ≤ ∑ |G| / c i`, then every element of `G` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- The size of the conjugacy class of `r` is `|G| / |C(r)|`. -/
theorem natCard_conjClass_mul_centralizer_Th (r : G) [Finite G] :
    Nat.card (ConjClasses.mk r).carrier * Nat.card (Subgroup.centralizer {r}) = Nat.card G := by
  classical
  have h1 : Nat.card (MulAction.orbit (ConjAct G) r) = (MulAction.stabilizer (ConjAct G) r).index :=
    (MulAction.index_stabilizer (ConjAct G) r).symm
  have h2 : Nat.card (MulAction.stabilizer (ConjAct G) r) = Nat.card (Subgroup.centralizer {r}) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨ConjAct.ofConjAct x.1, ?_⟩
        invFun := fun y => ⟨ConjAct.toConjAct y.1, ?_⟩
        left_inv := fun x => by simp
        right_inv := fun y => by simp }
    · have := x.2
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      have h3 : x.1 • h = h := this
      rw [ConjAct.smul_def] at h3
      try simp only [ConjAct.ofConjAct_toConjAct] at h3
      have := congrArg (· * (ConjAct.ofConjAct x.1)) h3
      simpa [mul_assoc] using this.symm
    · have := y.2
      rw [Subgroup.mem_centralizer_iff] at this
      have h3 := this r (Set.mem_singleton r)
      show ConjAct.toConjAct y.1 • r = r
      rw [ConjAct.smul_def]
      try simp only [ConjAct.ofConjAct_toConjAct]
      rw [← h3]; simp [mul_assoc]
  have h3 := Subgroup.card_mul_index (MulAction.stabilizer (ConjAct G) r)
  rw [h2, ← h1, ConjAct.orbit_eq_carrier_conjClasses] at h3
  rw [mul_comm]
  have : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  rw [this] at h3
  exact h3

/-- Class-partition criterion. -/
theorem commutatorSet_eq_univ_of_classes_Th [Finite G] {ι : Type*} (s : Finset ι) (r : ι → G)
    (c : ι → ℕ) (hr : ∀ i ∈ s, r i ∈ commutatorSet G)
    (hc : ∀ i ∈ s, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ IsConj (r i) (r j))
    (hsum : Nat.card G ≤ ∑ i ∈ s, Nat.card G / c i) :
    commutatorSet G = Set.univ := by
  classical
  have hfin := Fintype.ofFinite G
  let U : Finset G := s.biUnion fun i => (ConjClasses.mk (r i)).carrier.toFinset
  have hU : ∀ x ∈ U, x ∈ commutatorSet G := by
    intro x hx
    simp only [U, Finset.mem_biUnion, Set.mem_toFinset] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact mem_commutatorSet_of_isConj
      (ConjClasses.mem_carrier_iff_mk_eq.mp hxi |> ConjClasses.mk_eq_mk_iff_isConj.mp |>.symm)
      (hr i hi)
  have hdj : (s : Set ι).PairwiseDisjoint fun i => (ConjClasses.mk (r i)).carrier.toFinset := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_toFinset] at hx hx'
    exact hdisj i hi j hj hij
      (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm.trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp hx')))
  have hcard : U.card = ∑ i ∈ s, Nat.card (ConjClasses.mk (r i)).carrier := by
    rw [Finset.card_biUnion hdj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hle : ∀ i ∈ s, Nat.card G / c i ≤ Nat.card (ConjClasses.mk (r i)).carrier := by
    intro i hi
    have h := natCard_conjClass_mul_centralizer_Th (r i)
    have hpos : 0 < Nat.card (Subgroup.centralizer {r i}) := Nat.card_pos
    calc Nat.card G / c i ≤ Nat.card G / Nat.card (Subgroup.centralizer {r i}) :=
          Nat.div_le_div_left (hc i hi) hpos
      _ = _ := by rw [← h, Nat.mul_div_cancel _ hpos]
  have hUcard : Nat.card G ≤ U.card := by
    rw [hcard]; exact hsum.trans (Finset.sum_le_sum hle)
  have hUeq : U = Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ U
    rw [Nat.card_eq_fintype_card] at hUcard
    omega
  refine Set.eq_univ_of_forall fun g => hU g ?_
  rw [hUeq]; exact Finset.mem_univ g

end CFSG.LeanEval.Ore
