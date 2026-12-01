module

public import LeanEval.Ore.Sporadic.MLoc.BurnsideComm
public import CFSG.Sporadic.B
public import CFSG.Monster.Existence.BabyOrder

/-!
# Prime-order elements of the Baby Monster are commutators

`p ∥ |B|` for `p ∈ {11, 13, 17, 19, 23, 31, 47}` and `B` is simple, so Burnside's transfer
argument (`mem_commutatorSet_of_orderOf_simple`) applies.
-/

public section

namespace CFSG.LeanEval.Ore.M

open CFSG.Blueprint CFSG.Open

theorem prime_ord_mem_of_card {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hcard : Nat.card G = monsterBabyOrder) :
    ∀ p ∈ ({11, 13, 17, 19, 23, 31, 47} : Finset ℕ),
      ∀ g : G, orderOf g = p → g ∈ commutatorSet G := by
  intro p hp g hg
  have hna : ∃ a b : G, a * b ≠ b * a := by
    by_contra hna
    push Not at hna
    letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hna }
    have hp := (inferInstance : IsSimpleGroup G).prime_card
    rw [hcard] at hp
    have h2 : 2 ∣ monsterBabyOrder := by norm_num [monsterBabyOrder]
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    norm_num [monsterBabyOrder] at this
  have key : ∀ q : ℕ, q.Prime → q ∣ monsterBabyOrder → ¬ q ∣ monsterBabyOrder / q →
      orderOf g = q → g ∈ commutatorSet G := fun q hq hd hm hgq =>
    mem_commutatorSet_of_orderOf_simple hna hq
      (by rw [hcard]; exact factorization_eq_one_of_mul hq (Nat.mul_div_cancel' hd).symm hm) hgq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact key _ (by norm_num) (by norm_num [monsterBabyOrder]) (by norm_num [monsterBabyOrder]) hg

theorem B_prime_ord_mem : ∀ p ∈ ({11, 13, 17, 19, 23, 31, 47} : Finset ℕ),
    ∀ g : NativeSporadic.B, orderOf g = p → g ∈ commutatorSet NativeSporadic.B := by
  haveI : IsSimpleGroup NativeSporadic.B := CFSG.Sporadic.B.fam_b_simplicity
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by
      rw [CFSG.Monster.Existence.card_nativeB]; norm_num [monsterBabyOrder])
  exact prime_ord_mem_of_card (G := NativeSporadic.B) CFSG.Monster.Existence.card_nativeB

end CFSG.LeanEval.Ore.M
