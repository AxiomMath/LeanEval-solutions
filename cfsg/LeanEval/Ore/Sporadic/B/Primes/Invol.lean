module

public import LeanEval.Ore.Sporadic.B.Primes.Generic
public import CFSG.Monster.Existence.MilestoneInputs
public import CFSG.Monster.Existence.BabyOrder

/-!
# Involutions in `B`

`|B|` and its prime divisors, and the fact that elements of a prime order dividing no involution
centraliser order commute with no involution.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS

/-- `|B|` as in the corpus. -/
theorem card_B : Nat.card B = 2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 :=
  CFSG.Monster.Existence.card_nativeB

/-- No element of a prime order `p` that divides no involution-centraliser order commutes with an
involution of `B`. -/
theorem B_no_invol_commutes {p : ℕ} (hp : p.Prime) (hnot : ∀ k : Fin 4, ¬ p ∣ babyCentOrder k)
    {t z : B} (ht : orderOf t = p) (hz : orderOf z = 2) (hc : z * t = t * z) : False := by
  obtain ⟨k, hk⟩ := CFSG.Monster.Existence.babyTableIII.1 z hz
  apply hnot k
  rw [← hk.2]
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have hm : t ∈ Subgroup.centralizer ({z} : Set B) :=
    Subgroup.mem_centralizer_singleton_iff.2 hc.symm
  have := Subgroup.orderOf_dvd_natCard _ hm
  rwa [ht] at this

/-- The primes dividing `|B|` are `2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 47`. -/
theorem prime_dvd_card_B {q : ℕ} (hq : q.Prime) (h : q ∣ Nat.card B) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 31 ∨
      q = 47 := by
  rw [card_B,
    show 2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 =
      ([2 ^ 41, 3 ^ 13, 5 ^ 6, 7 ^ 2, 11, 13, 17, 19, 23, 31, 47] : List ℕ).prod by norm_num] at h
  obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_multiset_dvd (s := (↑([2 ^ 41, 3 ^ 13, 5 ^ 6, 7 ^ 2, 11,
    13, 17, 19, 23, 31, 47] : List ℕ) : Multiset ℕ)) (by simpa using h)
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hp : ∀ (r e : ℕ), r.Prime → q ∣ r ^ e → q = r := fun r e hr hd =>
    (Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hd)
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hp 2 41 (by norm_num) hqr)
  · exact Or.inr (Or.inl (hp 3 13 (by norm_num) hqr))
  · exact Or.inr (Or.inr (Or.inl (hp 5 6 (by norm_num) hqr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hp 7 2 (by norm_num) hqr))))
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr
    omega

end CFSG.LeanEval.Ore
