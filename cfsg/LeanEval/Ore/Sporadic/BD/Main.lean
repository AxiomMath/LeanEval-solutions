module

public import LeanEval.Ore.Sporadic.BD.Inputs
public import LeanEval.Ore.Sporadic.BD.Two
public import LeanEval.Ore.Sporadic.BD.Hodd17
public import LeanEval.Ore.Sporadic.BD.Hodd5A
public import LeanEval.Ore.Sporadic.BD.Hodd7
public import LeanEval.Ore.Sporadic.BD.Hodd5B

/-!
# Baby Monster: `commutatorSet B = univ` from the inputs of `Inputs.lean`
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.BMRows
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Monster.B.Pinned

/-- the order-47 root and the normalising element -/
noncomputable def t47 : B := Classical.choose B47_witness
noncomputable def x47 : B := Classical.choose (Classical.choose_spec B47_witness)

/-- Witnesses for the prime 47: `t47` has order 47 and is conjugated to `t47²` by `x47`. -/
theorem t47_spec : orderOf t47 = 47 ∧ x47 * t47 * x47⁻¹ = t47 ^ 2 :=
  Classical.choose_spec (Classical.choose_spec B47_witness)

/-- `T 47 = {t, t⁻¹}` -/
noncomputable def T47 : Set B := {t47, t47⁻¹}

theorem hT_47 : HT 47 T47 := (B47_cover t47 x47 t47_spec.1 t47_spec.2).1

theorem hodd_47 : HOdd 47 T47 := fun t ht _ => (B47_cover t47 x47 t47_spec.1 t47_spec.2).2 t ht

/-- `T 11 = {y11}` from the tuple -/
noncomputable def y11 : B := Classical.choose B11_tuple
noncomputable def T11 : Set B := {y11}

/-- Witness data for the prime 11: an element `y11` with the five-part decomposition and normaliser
element `n` conjugating `y11` to `y11²`, with the covering products being commutators. -/
theorem y11_spec : ∃ x0 x1 x2 x3 n : B, Sym5Parts y11 x0 x1 x2 x3 ∧ n * y11 * n⁻¹ = y11 ^ 2 ∧
    n * x0 = x0 * n ∧ n * x1 = x1 * n ∧ n * x2 = x2 * n ∧ n * x3 = x3 * n ∧
    y11 * x0 ∈ commutatorSet B ∧ y11 * (x0 * x1 * x2) ∈ commutatorSet B :=
  Classical.choose_spec B11_tuple

theorem hT_11 : HT 11 T11 := by
  intro s hs
  obtain ⟨x0, x1, x2, x3, n, P, hn, h0, h1, h2, h3, w1, w2⟩ := y11_spec
  exact ⟨y11, rfl, (B11_cover' P n hn h0 h1 h2 h3 w1 w2).1 s hs⟩

theorem hodd_11 : HOdd 11 T11 := by
  intro t ht _ g hg hgt hodd
  obtain ⟨x0, x1, x2, x3, n, P, hn, h0, h1, h2, h3, w1, w2⟩ := y11_spec
  have ht' : t = y11 := ht
  subst ht'
  exact (B11_cover' P n hn h0 h1 h2 h3 w1 w2).2 g hg hgt hodd

/-- `HT p {t, t⁻¹}` for `p ∥ |B|` from a normaliser witness `x t x⁻¹ = t ^ a` -/
theorem hT_pair {p a : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card B) (hnd : ¬ p ^ 2 ∣ Nat.card B)
    {t x : B} (ht : orderOf t = p) (hx : x * t * x⁻¹ = t ^ a)
    (hM : ∀ k, k < p → 0 < k → ∃ m ∈ [1, p - 1], ∃ j : ℕ, j < p ∧ (a ^ j * m) % p = k) :
    HT p {t, t⁻¹} := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  intro s hs
  obtain ⟨m, hm, hc⟩ := exists_conj_pow_mem hp hdvd hnd ht hx [1, p - 1] hM hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨t, by simp, by simpa using hc⟩
  · refine ⟨t⁻¹, by simp, ?_⟩
    have : t ^ (p - 1) = t⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le, ← ht, pow_orderOf_eq_one]
    rwa [this] at hc

/-! the chosen witnesses for `p = 13, 17, 19, 23, 31`; 13 is the kernel-checked `Slp13` data (54e3e89f) -/
noncomputable abbrev t13 : B := Slp13.tB
noncomputable abbrev x13 : B := Slp13.xB
/-- Witnesses for the prime 13: `t13` has order 13 and is conjugated to `t13²` by `x13`. -/
theorem t13_spec : orderOf t13 = 13 ∧ x13 * t13 * x13⁻¹ = t13 ^ 2 := by
  obtain ⟨h1, h2, -⟩ := Slp13.B13_data
  exact ⟨h1, h2⟩
noncomputable abbrev t17 : B := Slp17.tB
noncomputable abbrev x17 : B := Slp17.xB
/-- Witnesses for the prime 17: `t17` has order 17 and is conjugated to `t17³` by `x17`. -/
theorem t17_spec : orderOf t17 = 17 ∧ x17 * t17 * x17⁻¹ = t17 ^ 3 := by
  obtain ⟨h1, h2, -⟩ := Slp17.B17_data
  exact ⟨h1, h2⟩
noncomputable def t19 : B := Classical.choose B19_data
noncomputable def x19 : B := Classical.choose (Classical.choose_spec B19_data)
noncomputable def z19 : B := Classical.choose (Classical.choose_spec (Classical.choose_spec B19_data))
/-- Full witness data for the prime 19: normaliser relation, an involution `z19` commuting with
`t19` and `x19`, and `t19 z19` a commutator. -/
theorem t19_data : orderOf t19 = 19 ∧ x19 * t19 * x19⁻¹ = t19 ^ 2 ∧ z19 * z19 = 1 ∧ z19 ≠ 1 ∧
    z19 * t19 = t19 * z19 ∧ x19 * z19 = z19 * x19 ∧ t19 * z19 ∈ commutatorSet B :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec B19_data))
/-- Witnesses for the prime 19: `t19` has order 19 and is conjugated to `t19²` by `x19`. -/
theorem t19_spec : orderOf t19 = 19 ∧ x19 * t19 * x19⁻¹ = t19 ^ 2 := ⟨t19_data.1, t19_data.2.1⟩
noncomputable def t23 : B := Classical.choose B23_data
noncomputable def x23 : B := Classical.choose (Classical.choose_spec B23_data)
noncomputable def z23 : B := Classical.choose (Classical.choose_spec (Classical.choose_spec B23_data))
/-- Full witness data for the prime 23: normaliser relation, an involution `z23` commuting with
`t23` and `x23`, and `t23 z23` a commutator. -/
theorem t23_data : orderOf t23 = 23 ∧ x23 * t23 * x23⁻¹ = t23 ^ 2 ∧ z23 * z23 = 1 ∧ z23 ≠ 1 ∧
    z23 * t23 = t23 * z23 ∧ x23 * z23 = z23 * x23 ∧ t23 * z23 ∈ commutatorSet B :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec B23_data))
/-- Witnesses for the prime 23: `t23` has order 23 and is conjugated to `t23²` by `x23`. -/
theorem t23_spec : orderOf t23 = 23 ∧ x23 * t23 * x23⁻¹ = t23 ^ 2 := ⟨t23_data.1, t23_data.2.1⟩
noncomputable def t31 : B := Classical.choose B31_witness
noncomputable def x31 : B := Classical.choose (Classical.choose_spec B31_witness)
/-- Witnesses for the prime 31: `t31` has order 31 and is conjugated to `t31⁹` by `x31`. -/
theorem t31_spec : orderOf t31 = 31 ∧ x31 * t31 * x31⁻¹ = t31 ^ 9 :=
  Classical.choose_spec (Classical.choose_spec B31_witness)

noncomputable def T13 : Set B := {t13, t13⁻¹}
noncomputable def T17 : Set B := {t17, t17⁻¹}
noncomputable def T19 : Set B := {t19, t19⁻¹}
noncomputable def T23 : Set B := {t23, t23⁻¹}
noncomputable def T31 : Set B := {t31, t31⁻¹}

theorem hT_13 : HT 13 T13 := hT_pair (by norm_num) (by rw [card_B]; decide +kernel)
  (by rw [card_B]; decide +kernel) t13_spec.1 t13_spec.2 (by decide)
theorem hT_17 : HT 17 T17 := hT_pair (by norm_num) (by rw [card_B]; decide +kernel)
  (by rw [card_B]; decide +kernel) t17_spec.1 t17_spec.2 (by decide)
theorem hT_19 : HT 19 T19 := hT_pair (by norm_num) (by rw [card_B]; decide +kernel)
  (by rw [card_B]; decide +kernel) t19_spec.1 t19_spec.2 (by decide)
theorem hT_23 : HT 23 T23 := hT_pair (by norm_num) (by rw [card_B]; decide +kernel)
  (by rw [card_B]; decide +kernel) t23_spec.1 t23_spec.2 (by decide)
theorem hT_31 : HT 31 T31 := (B31_cover t31 x31 t47 x47 t31_spec.1 t31_spec.2 t47_spec.1 t47_spec.2).1

/-- The covering statement `HOdd 13 T13` for the prime 13. -/
theorem hodd_13' : HOdd 13 T13 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, h1, h2, h3, b12, b23, c13, n13, ht1, ht2, ht3, hx1, hx2, hx3, w1, w2, w3⟩ :=
    Slp13.B13_data
  exact fun t' h' _ => h13_cover ht hx h1 h2 h3 b12 b23 c13 n13 ht1.symm ht2.symm ht3.symm hx1 hx2 hx3
    (B13_card_centralizer_le _ _ ht hx) w1 w2 w3 t' h'
/-- The commutator set of `B` is closed under inversion. -/
theorem inv_mem_commutatorSet' {g : B} (h : g ∈ commutatorSet B) : g⁻¹ ∈ commutatorSet B := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨b, a, by rw [commutatorElement_inv]⟩

/-- `C(19A) = 19 × 2` (`cyc_cover_two`, e714a1ed) -/
theorem hodd_19' : HOdd 19 T19 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, hz, hz1, hzt, hxz, hw⟩ := t19_data
  refine fun t' h' _ => cyc_cover_two (by norm_num) (by norm_num) ht hx hz hz1 hzt hxz
    ((B19_card_centralizer_le t19 x19 ht hx).trans (by norm_num)) [(1, 0), (1, 1)] ?_ (by decide) t' h'
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show t19 ^ 1 * z19 ^ 0 ∈ _
    rw [pow_zero, mul_one]
    exact zpowers_subset_commutatorSet (by norm_num) ht hx (by norm_num) (Subgroup.npow_mem_zpowers _ _)
  · show t19 ^ 1 * z19 ^ 1 ∈ _
    rw [pow_one, pow_one]; exact hw

/-- `C(23A) = 23 × 2`; `t⁻¹ z = (t z)⁻¹` -/
theorem hodd_23' : HOdd 23 T23 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, hz, hz1, hzt, hxz, hw⟩ := t23_data
  have hinv : t23 ^ 22 = t23⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 22 + 1 = orderOf t23 by omega, pow_orderOf_eq_one]
  refine fun t' h' _ => cyc_cover_two (by norm_num) (by norm_num) ht hx hz hz1 hzt hxz
    ((B23_card_centralizer_le t23 x23 ht hx).trans (by norm_num)) [(1, 0), (1, 1), (22, 0), (22, 1)] ?_
    (by decide) t' h'
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · show t23 ^ 1 * z23 ^ 0 ∈ _
    rw [pow_zero, mul_one]
    exact zpowers_subset_commutatorSet (by norm_num) ht hx (by norm_num) (Subgroup.npow_mem_zpowers _ _)
  · show t23 ^ 1 * z23 ^ 1 ∈ _
    rw [pow_one, pow_one]; exact hw
  · show t23 ^ 22 * z23 ^ 0 ∈ _
    rw [pow_zero, mul_one]
    exact zpowers_subset_commutatorSet (by norm_num) ht hx (by norm_num) (Subgroup.npow_mem_zpowers _ _)
  · show t23 ^ 22 * z23 ^ 1 ∈ _
    have : t23 ^ 22 * z23 ^ 1 = (t23 * z23)⁻¹ := by
      have hzi : z23⁻¹ = z23 := inv_eq_of_mul_eq_one_right hz
      rw [pow_one, hinv, mul_inv_rev, hzi]
      calc t23⁻¹ * z23 = t23⁻¹ * (z23 * t23) * t23⁻¹ := by group
        _ = t23⁻¹ * (t23 * z23) * t23⁻¹ := by rw [hzt]
        _ = z23 * t23⁻¹ := by group
    rw [this]; exact inv_mem_commutatorSet' hw
theorem hodd_31 : HOdd 31 T31 := fun t ht _ =>
  (B31_cover t31 x31 t47 x47 t31_spec.1 t31_spec.2 t47_spec.1 t47_spec.2).2 t ht

/-- the root sets -/
noncomputable def T (p : Nat) : Set B :=
  if p = 3 then T3 else if p = 5 then T5 else if p = 7 then T7 else if p = 11 then T11
  else if p = 13 then T13 else if p = 17 then T17 else if p = 19 then T19
  else if p = 23 then T23 else if p = 31 then T31 else if p = 47 then T47 else ∅

/-- For an odd prime `p` dividing `|B|`, the root set `T p` is the explicit set `T3, T5, …, T47` for
the corresponding `p`. -/
theorem T_eq_of_prime {p : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ Nat.card B) :
    (p = 3 ∧ T p = T3) ∨ (p = 5 ∧ T p = T5) ∨ (p = 7 ∧ T p = T7) ∨ (p = 11 ∧ T p = T11) ∨
    (p = 13 ∧ T p = T13) ∨ (p = 17 ∧ T p = T17) ∨ (p = 19 ∧ T p = T19) ∨ (p = 23 ∧ T p = T23) ∨
    (p = 31 ∧ T p = T31) ∨ (p = 47 ∧ T p = T47) := by
  rcases prime_dvd_card_B hp hd with h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact absurd rfl hp2
  all_goals simp [T]

/-- The covering statement `HOdd p T` implies the weaker variant `HOdd' p T`. -/
theorem HOdd'_of_HOdd {p : Nat} {T : Set B} (h : HOdd p T) : HOdd' p T :=
  fun t ht hto g hg hgt hq _ _ => h t ht hto g hg hgt hq

/-- 3: the 2A-inverted reps (P3A) and the others (H_B3B) -/
theorem hodd'_3 : HOdd' 3 T3 := by
  intro t _ hto g hg hgt _ hpure hinv
  by_cases hA : InvA t
  · exact hodd3A t hto hA g hg hgt hpure hinv
  · exact hodd3B t hto hA g hg hgt hpure hinv

/-- 5: `sFiveA^c` (P5A) and `zFive^c` (H_B5B) -/
theorem hodd'_5 : HOdd' 5 T5 := by
  intro t ht hto g hg hgt hq hpure hinv
  have h3 : ¬ 3 ∣ orderOf g := hq 3 Nat.prime_three (by norm_num) (by norm_num)
  simp only [T5, Set.mem_setOf_eq] at ht
  obtain ⟨c, hc, rfl | rfl⟩ := ht
  · obtain ⟨hg', hgt'⟩ := pow_reduce5 orderOf_zFive hc hg hgt
    exact hodd5B_proved g hg' hgt' h3 hpure hinv
  · obtain ⟨hg', hgt'⟩ := pow_reduce5 orderOf_sFiveA hc hg hgt
    exact hodd5A_proved g hg' hgt' h3

/-- E1: all of `KB` (06aaedb0's `hKB_all`: all 60 Co2 classes) -/
theorem hKB : ∀ g ∈ H2, g ∈ commutatorSet B := fun g hg =>
  Sporadic.B.Extra.hKB_all hrep ⟨g, hg⟩

/-- 2B-rooted elements: if some power of `g` is conjugate to `zB`, then `g` is a commutator
(`hKB_all` + `C(zB) = KB`) -/
theorem two_B_root {g : B} (k : ℕ) (h : IsConj (g ^ k) zB) : g ∈ commutatorSet B :=
  mem_commutatorSet_of_pow_conj hzB hKB k h

/-- **Every element of the Baby Monster `B` is a commutator.** -/
theorem commutatorSet_B : commutatorSet B = Set.univ := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have hTall : ∀ p, p.Prime → p ≠ 2 → ∀ s : B, orderOf s = p → ∃ t ∈ T p, IsConj t s := by
    intro p hp hp2 s hs
    have hd : p ∣ Nat.card B := hs ▸ orderOf_dvd_natCard s
    rcases T_eq_of_prime hp hp2 hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
    exacts [hT_3 s hs, hT_5 s hs, hT_7 s hs, hT_11 s hs, hT_13 s hs, hT_17 s hs, hT_19 s hs,
      hT_23 s hs, hT_31 s hs, hT_47 s hs]
  refine commutatorSet_eq_univ_of_prio' H2 zB hzB hsyl hKB ?_ T hTall ?_
  · intro p hp hp2 g hg
    have hpp : ∀ {T' : Set B}, T p = T' → HOdd p T' → g ∈ commutatorSet B := fun e h =>
      pp_of_hodd hp (T p) (hTall p hp hp2) (e ▸ h) g hg
    by_cases hd : p ∣ Nat.card B
    · rcases T_eq_of_prime hp hp2 hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
        ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [B_three_power g hg, B_five_power g hg, hpp h hodd_7_proved, hpp h hodd_11, hpp h hodd_13',
        hpp h hodd_17', hpp h hodd_19', hpp h hodd_23', hpp h hodd_31, hpp h hodd_47]
    · -- `p ∤ |B|`: `g = 1`
      obtain ⟨k, hk⟩ := hg
      have : orderOf g = 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simpa using hk
        · exact absurd ((hk ▸ dvd_pow_self p hk0.ne').trans (orderOf_dvd_natCard g)) hd
      rw [orderOf_eq_one_iff.1 this]
      exact ⟨1, 1, commutatorElement_one_left 1⟩
  · intro p hp hp2 t ht hto g hg hgt hq hpure hinv
    have hd : p ∣ Nat.card B := hto ▸ orderOf_dvd_natCard t
    rcases T_eq_of_prime hp hp2 hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at ht
    exacts [hodd'_3 t ht hto g hg hgt hq hpure hinv, hodd'_5 t ht hto g hg hgt hq hpure hinv,
      hodd_7_proved t ht hto g hg hgt hq, hodd_11 t ht hto g hg hgt hq,
      hodd_13' t ht hto g hg hgt hq, hodd_17' t ht hto g hg hgt hq,
      hodd_19' t ht hto g hg hgt hq, hodd_23' t ht hto g hg hgt hq,
      hodd_31 t ht hto g hg hgt hq, hodd_47 t ht hto g hg hgt hq]

end CFSG.LeanEval.Ore.BD
