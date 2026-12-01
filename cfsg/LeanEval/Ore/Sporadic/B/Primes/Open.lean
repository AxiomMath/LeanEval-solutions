module

public import LeanEval.Ore.Sporadic.B.Primes.P47
public import LeanEval.Ore.Sporadic.B.Primes.FiveBSmall
public import LeanEval.Ore.Sporadic.B.C23.Parts
public import LeanEval.Ore.Sporadic.Local.CyclicThB
public import CFSG.HardMathSupport.Dickson.BMRows.CensusB7
public import LeanEval.Ore.Sporadic.B.Primes.Not47Three
public import LeanEval.Ore.Sporadic.BD.B3BInput
public import LeanEval.Ore.Sporadic.BD.Five
public import LeanEval.Ore.Sporadic.Local.CoverPrio3
public import CFSG.Monster.B.Pinned.Primes.FiveRelations

/-!
# Named open inputs for the B small primes

Every `sorry` of the B-primes pieces is one of the lemmas of this file (all other files are
sorry-free). Each docstring says what corpus data would discharge it.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.Monster.B.Pinned

/-- (3-elements; was OPEN) `47 ∤ |C_B(u)|` for every `u` of order 3: b612cfa3's `B_three_not_dvd_47`, with the
3B centraliser order from `BD.B3B.B3B_hcard`. Former note:
Corpus: `bThree_classes` (4 classes `phiB (t3 i)`) gives the classification; the centraliser
orders of 3A = 3×Fi22:2 (`TabBThreeACard`, tight upper bound 387370509926400) and 3B
(`3^{1+8}.2^{1+6}.U4(2).2`) are only available as *upper bounds*, so a divisibility /
exact-order statement for each class is still missing. -/
theorem B_open_three_not_dvd_47 (u : B) (hu : orderOf u = 3) :
    ¬ 47 ∣ Nat.card (centralizer ({u} : Set B)) := by
  obtain ⟨tB, htB, hc⟩ := BD.B3B.B3B_hcard
  exact B_three_not_dvd_47 tB htB hc u hu

/-- OPEN (5-elements). `47 ∤ |C_B(u)|` for every `u` of order 5, i.e. every element of order 5 is
conjugate to 5A or 5B and `47 ∤ |C(5A)|, |C(5B)|`.
Corpus: `TabBFiveCent.tabBFiveACard_holds` (non-tight bound 635065200 for 5A), `census_B_five`
(shape only); 5B (`5^{1+4}.2^{1+4}.A5.4`) has nothing.
Now: reduced to the 5B half below, via `BD.hT_5` and b612cfa3's 5A half (`Not47Five`).
OPEN (the 5B half): `47 ∤ |C(zFive)|` (b612cfa3 has the 5A half, `Not47Five`) -/
theorem B_open_fiveB_not_dvd_47 : ¬ 47 ∣ Nat.card (centralizer ({zFive} : Set B)) := by
  exact fiveB_not_dvd_47

/-- `47 ∤ |C_B(u)|` for `u` of order 5 (5A by Lagrange, 5B by `fiveB_not_dvd_47`). -/
theorem B_open_five_not_dvd_47 (u : B) (hu : orderOf u = 5) :
    ¬ 47 ∣ Nat.card (centralizer ({u} : Set B)) := by
  obtain ⟨t, ht, hc⟩ := BD.hT_5 u hu
  rw [← CFSG.Monster.Existence.natCard_centralizer_eq_of_isConj hc]
  simp only [BD.T5, Set.mem_setOf_eq] at ht
  obtain ⟨c, hc5, rfl | rfl⟩ := ht
  · rw [centralizer_pow_five_eq' orderOf_zFive hc5]; exact B_open_fiveB_not_dvd_47
  · rw [centralizer_pow_five_eq' orderOf_sFiveA hc5]; exact not_dvd_47_card_centralizer_sFiveA

/-- 7-elements: from the corpus `card_centralizer_seven_B_dvd` (`∣ 564480`). -/
theorem B_seven_not_dvd_47 (u : B) (hu : orderOf u = 7) :
    ¬ 47 ∣ Nat.card (centralizer ({u} : Set B)) := fun h =>
  absurd (h.trans (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_seven_B_dvd u hu))
    (by norm_num)

/-! ### `q`-part caps for 13, 17, 19, 23 (inputs of `Cyclic.b_card_centralizer_le`)

For `z` of order `p`, `C(z)` has prime support and `q`-parts bounded as below. Proof route: a
2-subgroup `Q ≤ C(z)` gives an involution `t ∈ Z(Q)` with `Q ≤ C_{C(t)}(z)`; with `babyTableIII`,
`C(t)` is one of the four involution centralisers (23 only in `C(2B) = 2^{1+22}.Co2`, 19 only
in `C(2A)`, 17 in 2A/2C/2D, 13 in 2A/2C), so the cap is a bound on the 2-part of
`C_{C(t)}(z)`. Odd primes `q ≠ p`: `p ∤ |C(u)|` for `u` of order `q` (needs the classes of
orders 3, 5, 7, 11, 13, ... and their centralisers; 11: `card_centralizer_eleven_B_eq`).
The bounds for 13, 17, 19 are now derived in `B/Primes/Chain.lean` / `P1323.lean`.
-/

/-- Prime-power constraints on `|C_B(z)|` for `z` of order 23. -/
theorem B23_open_parts (z : B) (hz : orderOf z = 23) :
    ∀ qa ∈ [(23, 1), (2, 10)], ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set B)) :=
  B23_parts z hz

end CFSG.LeanEval.Ore
