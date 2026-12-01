module

public import LeanEval.Ore.Sporadic.BD.Defs
public import LeanEval.Ore.Sporadic.BD.P3A.SideAsm
public import LeanEval.Ore.Sporadic.Fi23.Core
public import LeanEval.Ore.Sporadic.B.Slp31.Fact
public import LeanEval.Ore.Sporadic.B.Slp17.Fact
public import LeanEval.Ore.Sporadic.Local.CoverPrio3
public import LeanEval.Ore.Sporadic.Local.BA.ZB
public import LeanEval.Ore.Sporadic.B.Primes.P11Final
public import LeanEval.Ore.Sporadic.BD.Five
public import LeanEval.Ore.Sporadic.B.Slp19.Fact
public import LeanEval.Ore.Sporadic.B.Slp13.Fact
public import LeanEval.Ore.Sporadic.B.Primes.H13
public import LeanEval.Ore.Sporadic.Fi22b.Perm
public import LeanEval.Ore.Sporadic.BFive.Main
public import LeanEval.Ore.Sporadic.B.Primes.CycW
public import LeanEval.Ore.Sporadic.B.Slp23.Fact
public import LeanEval.Ore.Sporadic.BD.B3BInput
public import LeanEval.Ore.Sporadic.B.ThreeElements
public import LeanEval.Ore.Sporadic.BD.P3A.Main
public import LeanEval.Ore.Sporadic.B.Primes.P11
public import LeanEval.Ore.Sporadic.B.Primes.P11Gen
public import LeanEval.Ore.Sporadic.B.Primes.P11Done
public import LeanEval.Ore.Sporadic.B.Primes.P31
public import LeanEval.Ore.Sporadic.B.Primes.P1323
public import LeanEval.Ore.Sporadic.B.Primes.CycTwo
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenCensus
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23Census
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Baby Monster: the sorried inputs of the priority covering (`L0′`)

For each odd prime `p ∣ |B|` (3, 5, 7, 11, 13, 17, 19, 23, 31, 47): a set `T p` of representatives of the
order-`p` classes (`HT p (T p)`) and the covering statement `HOdd p (T p)` (every `g ∈ C(t)` with `t ∈ ⟨g⟩`
whose order is prime to the odd primes `< p` is a commutator).  For `p = 47` and `p = 11` the corpus pieces
`B47_cover`, `B11_cover` (branch `s-B-primes`) deliver both given the *witness* inputs below.
2-elements: `h2_elements` (`Two.lean`).  Everything marked `sorry` is an input.
-/

public section

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.BMRows
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Monster.B.Pinned

/-- classification of the order-`p` elements up to conjugacy, by the set `T` -/
@[expose] def HT (p : Nat) (T : Set B) : Prop := ∀ s : B, orderOf s = p → ∃ t ∈ T, IsConj t s

/-- covering inside the centraliser of the roots in `T` -/
@[expose] def HOdd (p : Nat) (T : Set B) : Prop :=
  ∀ t ∈ T, orderOf t = p → ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → g ∈ commutatorSet B

/-- the 2B involution `zB = dB²⁴` (`Local/BA/ZB.lean`), the centre of `KB` -/
@[expose] noncomputable def zB : B := Sporadic.Local.BA.zB

/-- L0‴ covering at the roots in `T`: as `HOdd`, but without pure `p`-elements (E2) and without elements
whose involution power is conjugate to `zB` (E1) -/
@[expose] def HOdd' (p : Nat) (T : Set B) : Prop :=
  ∀ t ∈ T, orderOf t = p → ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → ¬ (∃ k, orderOf g = p ^ k) →
    (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet B

/-! ### E1 (KB escape) and E2 (pure odd prime-power elements), tasks/spor-B-replan.md §1 -/

/-- E1: `C(zB) ≤ KB` (06aaedb0, `Local/BA/ZB.lean`) -/
theorem hzB : Subgroup.centralizer ({zB} : Set B) ≤ H2 := by
  exact Sporadic.Local.BA.centralizer_zB.le



/-- E2 (dbec1ebe, `B/ThreeElements.lean`): every 3-element is a commutator, given Ore(Fi23) -/
theorem ore_Fi23_input : commutatorSet CFSG.Blueprint.NativeSporadic.Fi23 = Set.univ :=
  CFSG.LeanEval.Ore.Fi23Core.ore_native
/-- Every element of `B` of 3-power order is a commutator. -/
theorem B_three_power : ∀ g : B, (∃ k, orderOf g = 3 ^ k) → g ∈ commutatorSet B :=
  fun g ⟨k, hk⟩ => BSylow.B_three_elements ore_Fi23_input k g hk

/-- E2-5 (dc11a2f2, `BFive/Main.lean`): every 5-element is a commutator -/
theorem B_five_power : ∀ g : B, (∃ k, orderOf g = 5 ^ k) → g ∈ commutatorSet B :=
  BFive.B_five_power

/-! ### 2-elements: `h2_elements` (`BD/Two.lean`, from the B-A class certificates `B/ExtraC*.lean`) -/

/-! ### `p = 47`: `B47_witness` is proved (`Slp47.B47_witness_ok`, kernel-checked SLP, 54e3e89f) -/

/-- There are `t, x ∈ B` with `t` of order 47 and `x t x⁻¹ = t²`. -/
theorem B47_witness : ∃ t x : B, orderOf t = 47 ∧ x * t * x⁻¹ = t ^ 2 := B47_witness_proved

/-! ### `p = 11` (`B11_cover'`, `B/Primes/P11Gen.lean`, for any `Sym5Parts` tuple) -/

/-- The tuple part is kernel-checked (`B11_parts_proved`, `Slp11.witness_ok`, registers 268, 402, 525, 540, 427,
776). It is existential, so the witnesses `w1`, `w2` must be checked for the *same* registers: this input is
discharged once `Slp11` also exports `y x₀`, `y x₀ x₁ x₂` as commutators (9ea295d6's words in the same program).
An `S₅ = ⟨x₀..x₃⟩` centralising `y` of order 11, `n` with `n y n⁻¹ = y²` centralising the `S₅`, and the
commutator witnesses `y x₀` (22a), `y x₀ x₁ x₂` (44a) -/
theorem B11_tuple : ∃ y x0 x1 x2 x3 n : B, Sym5Parts y x0 x1 x2 x3 ∧ n * y * n⁻¹ = y ^ 2 ∧
    n * x0 = x0 * n ∧ n * x1 = x1 * n ∧ n * x2 = x2 * n ∧ n * x3 = x3 * n ∧
    y * x0 ∈ commutatorSet B ∧ y * (x0 * x1 * x2) ∈ commutatorSet B := B11_tuple_proved

/-! ### the other primes: classification and covering (named sorries per prime) -/

/-- representatives of the classes of elements of order 3 (3A, 3B; corpus `bThree_classes`: ≤ 4 reps) -/
noncomputable def T3 : Set B :=
  Set.range fun i => CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23.phiB
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23.t3 i)
/-- the four Fi23-representatives cover the order-3 elements (corpus `bThree_classes`) -/
theorem hT_3 : HT 3 T3 := fun s hs => by
  obtain ⟨i, hi⟩ := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23.bThree_classes s hs
  exact ⟨_, ⟨i, rfl⟩, hi.symm⟩
/-- inverted by a 2A involution (the 3A side, `TabBThreeACard`'s hypothesis) -/
@[expose] def InvA (t : B) : Prop := ∃ v : B, CFSG.Monster.GMS.BabyInv 0 v ∧ v * t * v⁻¹ = t⁻¹

/-- `ore_fi22P` (s-Fi22b-main @406c4cc2, 224d8883) -/
theorem ore_fi22P_input : commutatorSet CFSG.Monster.B.Fischer.fi22P = Set.univ := ore_fi22P
/-- P3A outer coset `Q \ Q′` restricted to `3 ∤ o(q)` and not-2B power (6ceaec71; the B-witnesses
6b 6e 6f 12p 24i 30a 30c 30e 42a 42c + the Fi22:2 outer-class cover) -/
theorem P3AOuter_input : CFSG.HardMathSupport.Dickson.I271.P3AOuterR zB :=
  CFSG.HardMathSupport.Dickson.I271.P3AOuter_input_proved
/-- P3A (6ceaec71, `BD/P3A/Main.lean`): covering at the 2A-inverted order-3 elements -/
theorem hodd3A : ∀ s : B, orderOf s = 3 → InvA s →
    ∀ g ∈ Subgroup.centralizer ({s} : Set B), s ∈ Subgroup.zpowers g → (¬ ∃ k, orderOf g = 3 ^ k) →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet B :=
  CFSG.HardMathSupport.Dickson.I271.hodd3A_restricted zB ore_fi22P_input P3AOuter_input

/-- the 3B side: 848b0be3's `hodd3B_final` via `B3B.hodd3B_final'` (named inputs `H5_input`, `H5_zB`, `tp_input` in `BD/B3BInput.lean`) -/
theorem hodd3B : ∀ t : B, orderOf t = 3 → ¬ InvA t →
    ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g → (¬ ∃ k, orderOf g = 3 ^ k) →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet B :=
  B3B.hodd3B_final'

/-! `T5 = {zFive^c, sFiveA^c : 5 ∤ c}` and `hT_5` are in `BD/Five.lean` (C5, 42bcac7c; proved). -/
/-! P5A (covering at `sFiveA`): `BD/Hodd5A.hodd5A_proved`. -/
/-! H_B5B (covering at `zFive`): `BD/Hodd5B.hodd5B_proved`. -/
/-- order 7 (7A) -/
@[expose] noncomputable def T7 : Set B := {CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven.xSeven}
/-- one class of order 7 (corpus `bSeven_isConj`) -/
theorem hT_7 : HT 7 T7 := fun s hs =>
  ⟨_, rfl, CFSG.HardMathSupport.Timmesfeld.SporadicBalance.bSeven_isConj
    (orderOf_eq_prime CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven.bSevenElem_parts.x_pow
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven.bSevenElem_parts.x_ne) hs⟩
/-! `hodd_7 : HOdd 7 T7` is `BD/Hodd7.hodd_7_proved`. -/

/-! ### `p ∥ |B|`, `p = 13, 17, 19, 23, 31`: a normaliser witness and the covering for `{t, t⁻¹}`
`HT` follows from the witness (`hT_pair`, `Main.lean`).  The centraliser orders are
`B13/17/19/23_card_centralizer_le` (s-B-primes, modulo the named inputs of `B/Primes/Open.lean`); `p = 31` is
`B31_cover` (needs the 47-witness). -/

/-- an element of order 17 with `x t x⁻¹ = t³` (`17:16`, 17A) -/
theorem B17_witness : ∃ t x : B, orderOf t = 17 ∧ x * t * x⁻¹ = t ^ 3 :=
  ⟨_, _, Slp17.B17_data.1, Slp17.B17_data.2.1⟩
/-- 19A data (e714a1ed): `t` of order 19, `x t x⁻¹ = t²` (`19:18`), an involution `z` commuting with `t` and
`x` (`C(19A) = 19 × 2`), and the witness `t z ∈ commutatorSet B` (38a) -/
theorem B19_dataW : ∃ t x w : B, orderOf t = 19 ∧ x * t * x⁻¹ = t ^ 2 ∧ orderOf w = 38 ∧
    w ∈ commutatorSet B :=
  Slp19.B19_dataW_ok
/-- `B19_data` from the `z`-free data: conjugate `w²` into `⟨t⟩` (Sylow, `exists_conj_pow_mem`), then
`two_data_of_w` (`B/Primes/CycW.lean`; `|C(t)| ≤ 38`) -/
theorem B19_data : ∃ t x z : B, orderOf t = 19 ∧ x * t * x⁻¹ = t ^ 2 ∧ z * z = 1 ∧ z ≠ 1 ∧
    z * t = t * z ∧ x * z = z * x ∧ t * z ∈ commutatorSet B := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨t, x, w, ht, hx, hw, hwc⟩ := B19_dataW
  have hw2o : orderOf (w ^ 2) = 19 := by
    rw [orderOf_pow' w two_ne_zero, hw]; norm_num
  obtain ⟨m, hm, hc⟩ := exists_conj_pow_mem (p := 19) (by norm_num) (by rw [card_B]; decide +kernel)
    (by rw [card_B]; decide +kernel) ht hx [1] (by decide) hw2o
  obtain ⟨c, hcw⟩ := isConj_iff.1 hc
  set w' := c⁻¹ * w * c with hw'
  have hw'o : orderOf w' = 38 := by
    rw [hw', show c⁻¹ * w * c = c⁻¹ * w * c⁻¹⁻¹ by rw [inv_inv], orderOf_conj', hw]
  have hw'2 : w' ^ 2 ∈ Subgroup.zpowers t := by
    have : w' ^ 2 = t ^ m := by
      rw [hw', show c⁻¹ * w * c = c⁻¹ * w * c⁻¹⁻¹ by rw [inv_inv], conj_pow, ← hcw]; group
    rw [this]; exact Subgroup.npow_mem_zpowers t m
  have hw'c : w' ∈ commutatorSet B := by
    rw [hw', show c⁻¹ * w * c = c⁻¹ * w * c⁻¹⁻¹ by rw [inv_inv]]
    exact conj_mem_commutatorSet' hwc
  obtain ⟨z, h1, h2, h3, h4, h5⟩ := two_data_of_w (p := 19) (a := 2) (by norm_num) (by norm_num) ht hx
    (by norm_num) (by decide) hw'o hw'2 hw'c (B19_card_centralizer_le t x ht hx)
  exact ⟨t, x, z, ht, hx, h1, h2, h3, h4, h5⟩
/-- 23A data: as for 19 (`23:11 × 2`, `z` a 2B involution); witness `t z` (46a; `t⁻¹ z = (t z)⁻¹` is 46b) -/
theorem B23_data : ∃ t x z : B, orderOf t = 23 ∧ x * t * x⁻¹ = t ^ 2 ∧ z * z = 1 ∧ z ≠ 1 ∧
    z * t = t * z ∧ x * z = z * x ∧ t * z ∈ commutatorSet B :=
  Slp23.B23_data_ok
/-- an element of order 31 with `x t x⁻¹ = t⁹` (`31:15`, 31A/B) -/
theorem B31_witness : ∃ t x : B, orderOf t = 31 ∧ x * t * x⁻¹ = t ^ 9 :=
  Slp31.B31_witness_ok

/-! The covering at 17 is `hodd_17'` (`BD/Hodd17.lean`, for the concrete element `Slp17.tB`). -/

end CFSG.LeanEval.Ore.BD
