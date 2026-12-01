module

public import LeanEval.Ore.Sporadic.B.Primes.Open

/-!
# B-P, `p = 47`: exact centraliser orders

`|C_B(t)| = 47` for every element `t` of order 47.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup CFSG.Monster.GMS

/-- `Cyclic.nB` is the cardinality of `B`. -/
theorem nB_eq : Cyclic.nB = Nat.card B := by
  rw [card_B]; norm_num [Cyclic.nB]

/-- No element of order 2, 3, 5, 7 commutes with an element of order 47. -/
theorem B_no_small_commute_47 {u t : B} (ht : orderOf t = 47) (hu : (orderOf u).Prime)
    (hc : Commute u t) (hs : orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 5 ∨ orderOf u = 7) :
    False := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have hd : 47 ∣ Nat.card (centralizer ({u} : Set B)) :=
    ht ▸ Cyclic.orderOf_dvd_card_centralizer_of_commute hc
  rcases hs with h | h | h | h
  · obtain ⟨k, hk⟩ := CFSG.Monster.Existence.babyTableIII.1 u h
    exact not_dvd_babyCentOrder_47 k (hk.2 ▸ hd)
  · exact B_open_three_not_dvd_47 u h hd
  · exact B_open_five_not_dvd_47 u h hd
  · exact B_seven_not_dvd_47 u h hd

/-- `|C_B(t)| = 47` for `t` of order 47, from the normaliser witness `x t x⁻¹ = t²`. -/
theorem B47_card_centralizer (t x : B) (ht : orderOf t = 47) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) = 47 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have he0 : 23 ∣ orderOf (((2 : ℕ)) : ZMod 47) :=
    (Cyclic.orderOf_zmod_eq (p := 47) (k := 2) (e := 23) (by norm_num) (by decide +kernel)
      (by decide +kernel)).symm ▸ dvd_rfl
  refine Cyclic.card_centralizer_eq_of_arith (N := Cyclic.nB) (e0 := 23) (by norm_num) ht
    (nB_eq.symm) (by decide +kernel) hx he0
    [(47, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1)]
    (by intro qa h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro u hu hc
  have hdB : orderOf u ∣ Nat.card B := orderOf_dvd_natCard u
  rcases prime_dvd_card_B hu hdB with h | h | h | h | h | h | h | h | h | h | h
  · exact (B_no_small_commute_47 ht hu hc (Or.inl h)).elim
  · exact (B_no_small_commute_47 ht hu hc (Or.inr (Or.inl h))).elim
  · exact (B_no_small_commute_47 ht hu hc (Or.inr (Or.inr (Or.inl h)))).elim
  · exact (B_no_small_commute_47 ht hu hc (Or.inr (Or.inr (Or.inr h)))).elim
  all_goals (rw [h]; decide +kernel)

/-- `|C_B(s)| = 47` for every `s` of order 47. -/
theorem B47_card_centralizer_all (t x : B) (ht : orderOf t = 47) (hx : x * t * x⁻¹ = t ^ 2)
    {s : B} (hs : orderOf s = 47) : Nat.card (centralizer ({s} : Set B)) = 47 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  rw [Cyclic.card_centralizer_eq_of_orderOf_eq (p := 47) (by norm_num)
    (by rw [card_B]; decide +kernel) ht hs]
  exact B47_card_centralizer t x ht hx

end CFSG.LeanEval.Ore
