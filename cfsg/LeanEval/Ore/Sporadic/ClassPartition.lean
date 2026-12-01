module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Group.Subgroup.Finite
public import LeanEval.Ore.Sporadic.Criteria

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem card_class_mul (x : G) :
    Nat.card {y : G // IsConj x y} * Nat.card {g : G // g * x = x * g} = Nat.card G := by
  have e1 : {y : G // IsConj x y} ≃ MulAction.orbit (ConjAct G) x :=
    Equiv.subtypeEquivRight fun y => by rw [ConjAct.mem_orbit_conjAct, isConj_comm]
  have e2 : {g : G // g * x = x * g} ≃ MulAction.stabilizer (ConjAct G) x :=
    { toFun := fun g => ⟨ConjAct.toConjAct g.1, by
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, g.2,
          mul_inv_cancel_right]⟩
      invFun := fun c => ⟨ConjAct.ofConjAct c.1, by
        have h := c.2
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at h
        calc ConjAct.ofConjAct c.1 * x
            = ConjAct.ofConjAct c.1 * x * (ConjAct.ofConjAct c.1)⁻¹ * ConjAct.ofConjAct c.1 := by
              group
          _ = x * ConjAct.ofConjAct c.1 := by rw [h]⟩
      left_inv := fun g => rfl
      right_inv := fun c => rfl }
  rw [Nat.card_congr e1, Nat.card_congr e2, ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)]
  rfl

/-- The size of the conjugacy class of `g` is at least `|G| / c` for any `c ≥ |C_G(g)|`. -/
theorem card_div_le_card_conj_class [Finite G] (g : G) (c : ℕ)
    (hc : Nat.card (Subgroup.centralizer {g}) ≤ c) :
    Nat.card G / c ≤ Nat.card {x : G // IsConj g x} := by
  have hs : Nat.card (Subgroup.centralizer {g}) = Nat.card {x : G // x * g = g * x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [Subgroup.mem_centralizer_iff]; simp [eq_comm])
  apply Nat.div_le_of_le_mul
  rw [← card_class_mul g, mul_comm c]
  exact Nat.mul_le_mul_left _ (hs ▸ hc)

/-- Class-partition criterion: pairwise non-conjugate commutators whose classes (of size at least
`|G| / cᵢ`) cover at least `|G|` elements force every element to be a commutator. -/
theorem commutatorSet_eq_univ_of_classes [Finite G] {ι : Type*} [Fintype ι]
    (r : ι → G) (c : ι → ℕ) (hr : ∀ i, r i ∈ commutatorSet G)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hc : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hsum : Nat.card G ≤ ∑ i, Nat.card G / c i) :
    commutatorSet G = Set.univ := by
  classical
  have := Fintype.ofFinite G
  -- the set of commutators contains the disjoint union of the classes
  let S : Finset G := Finset.univ.filter (· ∈ commutatorSet G)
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
  have hsub : (Finset.univ.biUnion fun i => Finset.univ.filter (fun x => IsConj (r i) x)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    simpa [S] using mem_commutatorSet_of_isConj hi (hr i)
  have hcard : Nat.card G ≤ S.card := by
    calc Nat.card G ≤ ∑ i, Nat.card G / c i := hsum
      _ ≤ ∑ i, (Finset.univ.filter (fun x => IsConj (r i) x)).card := Finset.sum_le_sum fun i _ => hcls i
      _ = (Finset.univ.biUnion fun i => Finset.univ.filter (fun x => IsConj (r i) x)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card]
    exact le_antisymm (by rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _) hcard
  ext x
  simp only [Set.mem_univ, iff_true]
  have hx : x ∈ S := this ▸ Finset.mem_univ x
  simpa [S] using hx

/-- Variant: non-conjugacy of the representatives is witnessed by a conjugation invariant
(e.g. element order, trace, characteristic polynomial). -/
theorem commutatorSet_eq_univ_of_invariant [Finite G] {ι X : Type*} [Fintype ι]
    (f : G → X) (hf : ∀ a b, IsConj a b → f a = f b)
    (r : ι → G) (c : ι → ℕ) (hr : ∀ i, r i ∈ commutatorSet G)
    (hinj : Function.Injective (f ∘ r))
    (hc : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hsum : Nat.card G ≤ ∑ i, Nat.card G / c i) :
    commutatorSet G = Set.univ :=
  commutatorSet_eq_univ_of_classes r c hr
    (fun i j hij hconj => hij (hinj (hf _ _ hconj))) hc hsum

end CFSG.LeanEval.Ore
