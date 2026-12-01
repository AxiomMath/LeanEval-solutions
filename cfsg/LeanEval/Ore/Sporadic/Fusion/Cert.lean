module

public import LeanEval.Ore.Sporadic.Fusion.Transport
public import LeanEval.Ore.Sporadic.ClassPartition

/-!
# Fusion bounds on centraliser orders

If pairwise `K`-non-conjugate elements `kⱼ ∈ K ≤ G` all fuse to `g` in `G`, then
`|C_G(g)| · ∑ⱼ |K|/cⱼ ≤ F·|K|` where `F` bounds the fixed points of `g` on `G/K`.  Lemma
`card_centralizer_le` is the form used to bound centraliser orders for
`commutatorSet_eq_univ_of_classes`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- The `K`-classes of pairwise `K`-non-conjugate elements of `K` fusing to `g` in `G` contain at
least `∑ⱼ |K| / cⱼ` elements of `g^G ∩ K`. -/
theorem sum_div_le_card_conj_inter [Finite G] (K : Subgroup G) (g : G) {ι : Type*} [Fintype ι]
    (k : ι → K) (c : ι → ℕ) (hk : ∀ j, IsConj (k j : G) g)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (k i) (k j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {k j}) ≤ c j) :
    ∑ j, Nat.card K / c j ≤ Nat.card {x : K // IsConj (x : G) g} := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite {x : K // IsConj (x : G) g}
  let T : Finset {x : K // IsConj (x : G) g} := Finset.univ
  have hcls : ∀ j, Nat.card K / c j ≤
      (Finset.univ.filter (fun x : K => IsConj (k j) x)).card := by
    intro j
    refine (card_div_le_card_conj_class (k j) (c j) (hc j)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun j => Finset.univ.filter (fun x : K => IsConj (k j) x)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hne i j hij (hi.trans hj.symm)
  have hsub : (Finset.univ.biUnion fun j => Finset.univ.filter (fun x : K => IsConj (k j) x)) ⊆
      Finset.univ.filter (fun x : K => IsConj (x : G) g) := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨j, hj⟩ := hx
    exact ((MonoidHom.map_isConj K.subtype hj).symm).trans (hk j)
  calc ∑ j, Nat.card K / c j ≤ ∑ j, (Finset.univ.filter (fun x : K => IsConj (k j) x)).card :=
        Finset.sum_le_sum fun j _ => hcls j
    _ = (Finset.univ.biUnion fun j => Finset.univ.filter (fun x : K => IsConj (k j) x)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.filter (fun x : K => IsConj (x : G) g)).card := Finset.card_le_card hsub
    _ = Nat.card {x : K // IsConj (x : G) g} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Certificate form: `|C_G(g)| · ∑ⱼ |K|/cⱼ ≤ F · |K|`. -/
theorem card_centralizer_mul_sum_le [Finite G] (K : Subgroup G) (g : G) {ι : Type*} [Fintype ι]
    (k : ι → K) (c : ι → ℕ) (hk : ∀ j, IsConj (k j : G) g)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (k i) (k j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {k j}) ≤ c j)
    {X : Type*} [MulAction G X] [MulAction.IsPretransitive G X] (x₀ : X)
    (hK : MulAction.stabilizer G x₀ = K) (F : ℕ) (hF : Nat.card {x : X // g • x = x} ≤ F) :
    Nat.card (Subgroup.centralizer {g}) * ∑ j, Nat.card K / c j ≤ F * Nat.card K := by
  calc Nat.card (Subgroup.centralizer {g}) * ∑ j, Nat.card K / c j
      ≤ Nat.card (Subgroup.centralizer {g}) * Nat.card {x : K // IsConj (x : G) g} :=
        Nat.mul_le_mul_left _ (sum_div_le_card_conj_inter K g k c hk hne hc)
    _ = Nat.card {q : G ⧸ K // g • q = q} * Nat.card K :=
        card_centralizer_mul_card_conj_inter g K
    _ = Nat.card {x : X // g • x = x} * Nat.card K := by
        rw [card_fix_quotient_eq_card_fix x₀ hK g]
    _ ≤ F * Nat.card K := Nat.mul_le_mul_right _ hF

/-- Bound form, ready for `commutatorSet_eq_univ_of_classes`: `|C_G(g)| ≤ C` as soon as
`F · |K| ≤ C · ∑ⱼ |K|/cⱼ` with the sum positive. -/
theorem card_centralizer_le [Finite G] (K : Subgroup G) (g : G) {ι : Type*} [Fintype ι]
    (k : ι → K) (c : ι → ℕ) (hk : ∀ j, IsConj (k j : G) g)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (k i) (k j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {k j}) ≤ c j)
    {X : Type*} [MulAction G X] [MulAction.IsPretransitive G X] (x₀ : X)
    (hK : MulAction.stabilizer G x₀ = K) (F C : ℕ) (hF : Nat.card {x : X // g • x = x} ≤ F)
    (hpos : 0 < ∑ j, Nat.card K / c j)
    (hFC : F * Nat.card K ≤ C * ∑ j, Nat.card K / c j) :
    Nat.card (Subgroup.centralizer {g}) ≤ C := by
  have h := (card_centralizer_mul_sum_le K g k c hk hne hc x₀ hK F hF).trans hFC
  exact Nat.le_of_mul_le_mul_right h hpos

end CFSG.LeanEval.Ore
