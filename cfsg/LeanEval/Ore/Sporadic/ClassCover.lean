module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Conjugacy-class cover criterion

`|class of r| · |C_G(r)| = |G|`, and a counting criterion: pairwise non-conjugate representatives
`r i` with centraliser orders bounded by `c i` and `|G| ≤ Σ |G| / c i` cover all conjugacy classes.
Consequently, if every representative is a commutator, `commutatorSet G = univ`. This is the
explicit-computation route for the sporadic groups (centraliser orders from the ATLAS of Finite
Groups, Conway et al. 1985).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G] [Finite G]

/-- The conjugacy class of `r` has `|G| / |C_G(r)|` elements. -/
theorem card_conj_class_mul (r : G) :
    Nat.card {g : G // IsConj r g} * Nat.card (Subgroup.centralizer {r}) = Nat.card G := by
  have h := Subgroup.card_mul_index (MulAction.stabilizer (ConjAct G) r)
  rw [MulAction.index_stabilizer] at h
  have e1 : Nat.card (MulAction.orbit (ConjAct G) r) = Nat.card {g : G // IsConj r g} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun g => by rw [ConjAct.mem_orbit_conjAct, isConj_comm])
  have e2 : Nat.card (MulAction.stabilizer (ConjAct G) r) = Nat.card (Subgroup.centralizer {r}) := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨ConjAct.ofConjAct x.1, ?_⟩, fun x => ⟨ConjAct.toConjAct x.1, ?_⟩,
      fun x => by simp, fun x => by simp⟩
    · have := x.2
      rw [MulAction.mem_stabilizer_iff] at this
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h2 : ConjAct.ofConjAct x.1 * r = r * ConjAct.ofConjAct x.1 := by
        rw [ConjAct.smul_def] at this
        simpa [mul_inv_eq_iff_eq_mul] using this
      exact h2
    · rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def]
      have := Subgroup.mem_centralizer_singleton_iff.mp x.2
      simp only [ConjAct.ofConjAct_toConjAct]
      rw [mul_inv_eq_iff_eq_mul]
      exact this
  rw [← Nat.card_coe_set_eq] at h
  rw [← e1, ← e2, mul_comm, h]
  exact Nat.card_congr ConjAct.ofConjAct.toEquiv

/-- Class-cover criterion: pairwise non-conjugate representatives `r i` with certified upper bounds
`c i` on centraliser orders, and `Nat.card G ≤ Σ Nat.card G / c i`, cover `G` up to conjugacy. -/
theorem exists_isConj_of_class_cover {k : ℕ} (r : Fin k → G) (c : Fin k → ℕ)
    (hc : ∀ i, 0 < c i) (hcent : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hsum : Nat.card G ≤ ∑ i, Nat.card G / c i) (g : G) : ∃ i, IsConj (r i) g := by
  classical
  haveI := Fintype.ofFinite G
  set S : Fin k → Finset G := fun i => Finset.univ.filter (fun x => IsConj (r i) x) with hS
  have hcard : ∀ i, Nat.card G / c i ≤ (S i).card := by
    intro i
    apply Nat.div_le_of_le_mul
    have h := card_conj_class_mul (r i)
    have h1 : Nat.card {x : G // IsConj (r i) x} = (S i).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1] at h
    calc Nat.card G = (S i).card * Nat.card (Subgroup.centralizer {r i}) := h.symm
      _ ≤ (S i).card * c i := Nat.mul_le_mul_left _ (hcent i)
      _ = c i * (S i).card := mul_comm _ _
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact hne i j hij (hxi.trans hxj.symm)
  have hU : (Finset.univ.biUnion S).card = ∑ i, (S i).card := Finset.card_biUnion hdisj
  have hle : Nat.card G ≤ (Finset.univ.biUnion S).card := by
    rw [hU]; exact hsum.trans (Finset.sum_le_sum fun i _ => hcard i)
  have huniv : Finset.univ.biUnion S = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    rw [Fintype.card_eq_nat_card]; exact hle
  have hg : g ∈ Finset.univ.biUnion S := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
  exact ⟨i, by simpa [hS] using hi⟩

/-- Consequently, if every representative is a commutator, so is every element. -/
theorem commutatorSet_eq_univ_of_class_cover {k : ℕ} (r : Fin k → G) (c : Fin k → ℕ)
    (hc : ∀ i, 0 < c i) (hcent : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hsum : Nat.card G ≤ ∑ i, Nat.card G / c i)
    (hcomm : ∀ i, r i ∈ commutatorSet G) : commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨i, hi⟩ := exists_isConj_of_class_cover r c hc hcent hne hsum g
  exact mem_commutatorSet_of_isConj hi (hcomm i)

end CFSG.LeanEval.Ore
