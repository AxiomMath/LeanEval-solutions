module

public import LeanEval.Ore.Sporadic.B.Primes.P31
public import LeanEval.Ore.Sporadic.B.Primes.P31Odd
public import CFSG.HardMathSupport.Dickson.BMRows.CensusB11

/-! `|C_B(t)| = 31` for `t` of order 31, following `P47Exact`.  Only the primes 2, 3, 5, 7 of `|B|` need an
exclusion (11, 13, 17, 19, 23, 31, 47 divide `ppProd l`): 2 `babyTableIII`; 3 `B_three_not_dvd_31`; 5
`B_five_not_dvd_31` (input `h5B`); 7 corpus `card_centralizer_seven_B_dvd`. -/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup CFSG.Monster.GMS CFSG.Monster.B.Pinned

/-- `|C_B(s)| = 31` for `s` of order 31, given the 31- and 47-witnesses and the exclusions. -/
theorem B31_card_centralizer (t x : B) (ht : orderOf t = 31) (hx : x * t * x⁻¹ = t ^ 9)
    (tB : B) (htB : orderOf tB = 3) (hcard : Nat.card (centralizer ({tB} : Set B)) = 65303470080)
    (h5B : ¬ 31 ∣ Nat.card (centralizer ({zFive} : Set B)))
    (t47 x47 : B) (h47 : orderOf t47 = 47) (hx47 : x47 * t47 * x47⁻¹ = t47 ^ 2) :
    Nat.card (centralizer ({t} : Set B)) = 31 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have he0 : 15 ∣ orderOf (((9 : ℕ)) : ZMod 31) :=
    (Cyclic.orderOf_zmod_eq (p := 31) (k := 9) (e := 15) (by norm_num) (by decide +kernel)
      (by decide +kernel)).symm ▸ dvd_rfl
  refine Cyclic.card_centralizer_eq_of_arith (N := Cyclic.nB) (e0 := 15) (by norm_num) ht
    (nB_eq.symm) (by decide +kernel) hx he0
    [(31, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
    (by intro qa h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro u hu hc
  have hdB : orderOf u ∣ Nat.card B := orderOf_dvd_natCard u
  have hd : 31 ∣ Nat.card (centralizer ({u} : Set B)) :=
    ht ▸ Cyclic.orderOf_dvd_card_centralizer_of_commute hc
  rcases prime_dvd_card_B hu hdB with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨k, hk⟩ := CFSG.Monster.Existence.babyTableIII.1 u h
    exact (not_dvd_babyCentOrder_31 k (hk.2 ▸ hd)).elim
  · exact (B_three_not_dvd_31 tB htB hcard u h hd).elim
  · exact (B_five_not_dvd_31 h5B u h hd).elim
  · have := hd.trans (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_seven_B_dvd u h)
    norm_num at this
  · rw [CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_eleven_B_eq u h] at hd
    norm_num at hd
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
  · have hC := B47_card_centralizer_all t47 x47 h47 hx47 h
    have := orderOf_dvd_of_commute_card hc hC
    rw [ht] at this
    omega

/-- `|C_B(s)| = 31` for every `s` of order 31, so `≤ 31`. -/
theorem B31_card_centralizer_le (t x : B) (ht : orderOf t = 31) (hx : x * t * x⁻¹ = t ^ 9)
    (tB : B) (htB : orderOf tB = 3) (hcard : Nat.card (centralizer ({tB} : Set B)) = 65303470080)
    (h5B : ¬ 31 ∣ Nat.card (centralizer ({zFive} : Set B)))
    (t47 x47 : B) (h47 : orderOf t47 = 47) (hx47 : x47 * t47 * x47⁻¹ = t47 ^ 2) :
    ∀ s : B, orderOf s = 31 → Nat.card (centralizer ({s} : Set B)) ≤ 31 := by
  intro s hs
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  rw [Cyclic.card_centralizer_eq_of_orderOf_eq (p := 31) (by norm_num)
    (by rw [card_B]; decide +kernel) ht hs]
  exact (B31_card_centralizer t x ht hx tB htB hcard h5B t47 x47 h47 hx47).le

end CFSG.LeanEval.Ore
