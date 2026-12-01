module

public import LeanEval.Ore.Sporadic.ThD.NonConj
public import LeanEval.Ore.Sporadic.ClassPartitionTh
public import LeanEval.Ore.Sporadic.Criteria
public import CFSG.Sporadic.Th.KernelCentJ

/-!
# Th, Ore: cover and exactness of the representatives

From non-conjugacy, `|C(reps i)| ≤ cc i` and the class equation `|Th| ≤ Σ |Th|/cc i` (an equality) one gets
that the classes of the `reps i` partition `Th` (`reps_cover`) and that every bound is an equality
(`reps_exact`).  With this, a commutator witness for a representative of odd order with a unique
`(order, |C|)` signature is automatic (`comm_odd_unique`): `g ~ g²` by counting.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th.Kernel

theorem cc_pos (i : Fin 48) : 0 < cc i := by
  revert i; decide +kernel

theorem ord_pos (i : Fin 48) : 0 < ord i := by
  revert i; decide +kernel

theorem cc_dvd (i : Fin 48) : cc i ∣ 90745943887872000 := by
  revert i; decide +kernel

/-- the classes of the representatives cover `Th`, and the centraliser bounds are exact -/
theorem cover_exact :
    (∀ g : ThG, ∃ i, IsConj g (reps i)) ∧ ∀ i, Nat.card (Subgroup.centralizer {reps i}) = cc i := by
  classical
  haveI := finite_thG
  have hfin := Fintype.ofFinite ThG
  let s : Finset (Fin 48) := Finset.univ
  let U : Finset ThG := s.biUnion fun i => (ConjClasses.mk (reps i)).carrier.toFinset
  have hdj : (s : Set (Fin 48)).PairwiseDisjoint fun i => (ConjClasses.mk (reps i)).carrier.toFinset := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_toFinset] at hx hx'
    exact nonconj_reps i j hij
      (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm.trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp hx')))
  have hcard : U.card = ∑ i ∈ s, Nat.card (ConjClasses.mk (reps i)).carrier := by
    rw [Finset.card_biUnion hdj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hle : ∀ i ∈ s, Nat.card ThG / cc i ≤ Nat.card (ConjClasses.mk (reps i)).carrier := by
    intro i _
    have h := natCard_conjClass_mul_centralizer_Th (reps i)
    have hpos : 0 < Nat.card (Subgroup.centralizer {reps i}) := Nat.card_pos
    calc Nat.card ThG / cc i ≤ Nat.card ThG / Nat.card (Subgroup.centralizer {reps i}) :=
          Nat.div_le_div_left (reps_card i) hpos
      _ = _ := by rw [← h, Nat.mul_div_cancel _ hpos]
  have hsum : Nat.card ThG ≤ ∑ i ∈ s, Nat.card ThG / cc i := by
    rw [card_thG]; exact class_sum
  have hUle : U.card ≤ Nat.card ThG := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ U
  have hsum_le : ∑ i ∈ s, Nat.card ThG / cc i ≤ ∑ i ∈ s, Nat.card (ConjClasses.mk (reps i)).carrier :=
    Finset.sum_le_sum hle
  have heq : ∑ i ∈ s, Nat.card ThG / cc i = ∑ i ∈ s, Nat.card (ConjClasses.mk (reps i)).carrier := by
    omega
  have hall : ∀ i ∈ s, Nat.card ThG / cc i = Nat.card (ConjClasses.mk (reps i)).carrier :=
    (Finset.sum_eq_sum_iff_of_le hle).1 heq
  refine ⟨?_, fun i => ?_⟩
  · have hUge : Nat.card ThG ≤ U.card := by rw [hcard]; exact hsum.trans hsum_le
    have hN : Nat.card ThG = Fintype.card ThG := Nat.card_eq_fintype_card
    have hUeq : U = Finset.univ := by
      apply Finset.eq_univ_of_card
      omega
    intro g
    have : g ∈ U := by rw [hUeq]; exact Finset.mem_univ g
    simp only [U, Finset.mem_biUnion, Set.mem_toFinset] at this
    obtain ⟨i, _, hi⟩ := this
    exact ⟨i, (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hi))⟩
  · have h := natCard_conjClass_mul_centralizer_Th (reps i)
    rw [← hall i (Finset.mem_univ i)] at h
    have hd := cc_dvd i
    rw [card_thG] at h
    have hpos : 0 < 90745943887872000 / cc i := Nat.div_pos (Nat.le_of_dvd (by norm_num) hd) (cc_pos i)
    have h2 : 90745943887872000 / cc i * Nat.card (Subgroup.centralizer {reps i}) =
        90745943887872000 / cc i * cc i := by
      rw [h, Nat.div_mul_cancel hd]
    exact Nat.eq_of_mul_eq_mul_left hpos h2

theorem reps_cover (g : ThG) : ∃ i, IsConj g (reps i) := cover_exact.1 g

theorem reps_exact (i : Fin 48) : Nat.card (Subgroup.centralizer {reps i}) = cc i := cover_exact.2 i

/-- a representative of odd order whose `(order, |C|)` signature is unique is a commutator -/
theorem comm_odd_unique (i : Fin 48) (hodd : Odd (ord i))
    (huniq : ∀ j : Fin 48, ord j = ord i → cc j = cc i → j = i) : reps i ∈ commutatorSet ThG := by
  haveI := finite_thG
  set g := reps i with hg
  obtain ⟨m, hm⟩ := hodd
  have ho : orderOf g = ord i := reps_order i
  have hopos : 0 < orderOf g := by rw [ho]; omega
  have hg2 : orderOf (g ^ 2) = ord i := by
    rw [orderOf_pow' _ (by norm_num), ho]
    have : Nat.gcd (ord i) 2 = 1 := by rw [hm]; simp [Nat.gcd_comm]
    rw [this]; simp
  have hc2 : Nat.card (Subgroup.centralizer ({g ^ 2} : Set ThG)) = cc i := by
    refine le_antisymm ?_ ?_
    · have h1 : (g ^ 2) ^ (m + 1) = g := by
        rw [← pow_mul, show 2 * (m + 1) = ord i + 1 by omega, pow_succ, ← ho, pow_orderOf_eq_one, one_mul]
      calc Nat.card (Subgroup.centralizer ({g ^ 2} : Set ThG))
          ≤ Nat.card (Subgroup.centralizer ({(g ^ 2) ^ (m + 1)} : Set ThG)) :=
            card_centralizer_pow_le (g ^ 2) (m + 1)
        _ = cc i := by rw [h1]; exact reps_exact i
    · rw [← reps_exact i]; exact card_centralizer_pow_le g 2
  obtain ⟨j, hj⟩ := reps_cover (g ^ 2)
  have hoj : ord j = ord i := by rw [← reps_order j, ← hg2]; exact (orderOf_eq_of_isConj hj).symm
  have hcj : cc j = cc i := by
    rw [← reps_exact j, ← hc2]; exact (card_centralizer_conj hj).symm
  have hji := huniq j hoj hcj
  subst hji
  obtain ⟨x, hx⟩ := isConj_iff.1 hj.symm
  exact mem_commutatorSet_of_conj_sq' x hx hopos

/-- a representative with a unique `(order, |C|)` signature is real -/
theorem reps_real (j : Fin 48) (huniq : ∀ k : Fin 48, ord k = ord j → cc k = cc j → k = j) :
    IsConj (reps j) (reps j)⁻¹ := by
  obtain ⟨k, hk⟩ := reps_cover (reps j)⁻¹
  have hok : ord k = ord j := by
    rw [← reps_order k, ← reps_order j, ← orderOf_inv (reps j)]
    exact (orderOf_eq_of_isConj hk).symm
  have hck : cc k = cc j := by
    rw [← reps_exact k, ← reps_exact j, ← card_centralizer_inv (reps j)]
    exact (card_centralizer_conj hk).symm
  have := huniq k hok hck
  subst this
  exact hk.symm

/-- `reps i = s²` up to conjugacy for a real `s = reps j` of order `2 · ord i`, when `ord i` is unique
among the classes -/
theorem comm_sq_real (i j : Fin 48) (hord : ord j = 2 * ord i)
    (huniq_order : ∀ k : Fin 48, ord k = ord i → k = i)
    (hj : ∀ k : Fin 48, ord k = ord j → cc k = cc j → k = j) : reps i ∈ commutatorSet ThG := by
  haveI := finite_thG
  obtain ⟨c, hc⟩ := isConj_iff.1 (reps_real j hj)
  have h1 : reps j ^ 2 ∈ commutatorSet ThG := sq_mem_commutatorSet_of_conj_inv c hc
  have hopos : 0 < ord i := ord_pos i
  have hs2 : orderOf (reps j ^ 2) = ord i := by
    rw [orderOf_pow' _ (by norm_num), reps_order j, hord]
    have : Nat.gcd (2 * ord i) 2 = 2 := by simp
    rw [this]; omega
  obtain ⟨k, hk⟩ := reps_cover (reps j ^ 2)
  have hok : ord k = ord i := by
    rw [← reps_order k, ← hs2]; exact (orderOf_eq_of_isConj hk).symm
  have := huniq_order k hok
  subst this
  exact mem_commutatorSet_of_isConj hk h1

/-- squaring on the classes: `reps i ^ 2 ~ reps (sqCls i)` -/
noncomputable def sqCls (i : Fin 48) : Fin 48 := Classical.choose (reps_cover (reps i ^ 2))

theorem sqCls_spec (i : Fin 48) : IsConj (reps i ^ 2) (reps (sqCls i)) :=
  Classical.choose_spec (reps_cover (reps i ^ 2))

theorem sqCls_iter (i : Fin 48) (t : ℕ) :
    IsConj (reps i ^ 2 ^ t) (reps ((sqCls)^[t] i)) := by
  induction t with
  | zero => simpa using IsConj.refl (reps i)
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact (ih.pow 2).trans (sqCls_spec _)

theorem sqCls_ord (i : Fin 48) (hodd : Odd (ord i)) : ord (sqCls i) = ord i := by
  have h := sqCls_spec i
  rw [← reps_order (sqCls i), ← reps_order i, ← orderOf_eq_of_isConj h]
  obtain ⟨m, hm⟩ := hodd
  rw [orderOf_pow' _ (by norm_num), reps_order i]
  have : Nat.gcd (ord i) 2 = 1 := by rw [hm]; simp [Nat.gcd_comm]
  rw [this]; simp

theorem sqCls_cc (i : Fin 48) (hodd : Odd (ord i)) : cc (sqCls i) = cc i := by
  haveI := finite_thG
  have h := sqCls_spec i
  obtain ⟨m, hm⟩ := hodd
  have ho : orderOf (reps i) = ord i := reps_order i
  have h1 : (reps i ^ 2) ^ (m + 1) = reps i := by
    rw [← pow_mul, show 2 * (m + 1) = ord i + 1 by omega, pow_succ, ← ho, pow_orderOf_eq_one, one_mul]
  have hc2 : Nat.card (Subgroup.centralizer ({reps i ^ 2} : Set ThG)) = cc i := by
    refine le_antisymm ?_ ?_
    · calc Nat.card (Subgroup.centralizer ({reps i ^ 2} : Set ThG))
          ≤ Nat.card (Subgroup.centralizer ({(reps i ^ 2) ^ (m + 1)} : Set ThG)) :=
            card_centralizer_pow_le (reps i ^ 2) (m + 1)
        _ = cc i := by rw [h1]; exact reps_exact i
    · rw [← reps_exact i]; exact card_centralizer_pow_le (reps i) 2
  rw [← reps_exact (sqCls i), ← hc2]; exact (card_centralizer_conj h).symm

/-- `31a`, `31b` are commutators: squaring (`k = 2`, of order `5` modulo `31`) fixes both classes -/
theorem comm_31 (i : Fin 48) (hi : i = 41 ∨ i = 42) : reps i ∈ commutatorSet ThG := by
  haveI := finite_thG
  have hS : ∀ j : Fin 48, ord j = 31 → cc j = 31 → j = 41 ∨ j = 42 := by decide +kernel
  have hmem : ∀ j : Fin 48, (j = 41 ∨ j = 42) → (sqCls j = 41 ∨ sqCls j = 42) := by
    intro j hj
    have hodd : Odd (ord j) := by rcases hj with rfl | rfl <;> decide
    have h1 := sqCls_ord j hodd
    have h2 := sqCls_cc j hodd
    rcases hj with rfl | rfl <;> exact hS _ (by rw [h1]; decide) (by rw [h2]; decide)
  have hfix : ∀ j : Fin 48, (j = 41 ∨ j = 42) → (sqCls)^[5] j = j := by
    intro j hj
    have hc := sqCls_iter j 5
    have hord : orderOf (reps j) = 31 := by rw [reps_order]; rcases hj with rfl | rfl <;> decide
    have e : reps j ^ 2 ^ 5 = reps j := by
      rw [show 2 ^ 5 = 31 + 1 by norm_num, pow_succ, ← hord, pow_orderOf_eq_one, one_mul]
    rw [e] at hc
    by_contra hne
    exact nonconj_reps j _ (Ne.symm hne) hc
  have hfi : sqCls i = i := by
    rcases hi with rfl | rfl
    · rcases hmem 41 (Or.inl rfl) with h | h
      · exact h
      · exfalso
        have h2 := hfix 41 (Or.inl rfl)
        rcases hmem 42 (Or.inr rfl) with h' | h'
        · simp [Function.iterate_succ_apply', h, h'] at h2
        · simp [Function.iterate_succ_apply', h, h'] at h2
    · rcases hmem 42 (Or.inr rfl) with h | h
      · exfalso
        have h2 := hfix 42 (Or.inr rfl)
        rcases hmem 41 (Or.inl rfl) with h' | h'
        · simp [Function.iterate_succ_apply', h, h'] at h2
        · simp [Function.iterate_succ_apply', h, h'] at h2
      · exact h
  obtain ⟨x, hx⟩ := isConj_iff.1 ((sqCls_spec i).trans (by rw [hfi])).symm
  have hopos : 0 < orderOf (reps i) := by rw [reps_order]; exact ord_pos i
  exact mem_commutatorSet_of_conj_sq' x hx hopos

end CFSG.LeanEval.Ore.ThD
