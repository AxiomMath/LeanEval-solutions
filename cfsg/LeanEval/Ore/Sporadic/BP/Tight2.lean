module

public import LeanEval.Ore.Sporadic.BP.B17
public import LeanEval.Ore.Sporadic.BP.F4Emb
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThirteenCap

/-!
# B: the 2-parts of `|C_B(z)|` for `z` of order 13 and 17

`2^7 ∤ |C_B(z13)|` and `2^4 ∤ |C_B(z17)|`.  A 2-subgroup `Q ≤ C(z)` has a central involution `t`;
`t` is of class 0 (`capB`/`cap13`: `|C(t) ∩ C(z)| ≤ 52, 68`) or class 3 (`F₄(2)` component of index 8,
centralisers of order-`p` elements of `F₄(2)` are small by `F₄(2) ↪ ²E₆(2)`).
-/

public section

set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BP

open Subgroup CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS
  CFSG.Monster.Existence CFSG.LieType.Chevalley.C2E6Std
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThirteen

theorem F4_cent_le (p M : ℕ) [Fact p.Prime] (hp2 : ¬ p ^ 2 ∣ Nat.card stdGroup) (r : stdGroup)
    (hr : orderOf r = p) (hc : Nat.card (centralizer ({r} : Set stdGroup)) = M)
    (y : adjointGroup Tag.F4 (ZMod 2)) (hy : orderOf y = p) :
    Nat.card (centralizer ({y} : Set (adjointGroup Tag.F4 (ZMod 2)))) ≤ M := by
  have hfin : Finite stdGroup := StdOdd.Cert.rgrp_finite
  obtain ⟨f, hf⟩ := exists_injective_F4_stdGroup
  have hfy : orderOf (f y) = p := by rw [orderOf_injective f hf y]; exact hy
  rw [← hc, ← StdOdd.Cert.card_centralizer_eq_of_sylow_prime hp2 hr hfy]
  refine Nat.card_le_card_of_injective
    (fun c => ⟨f c, ?_⟩) (fun a b h => Subtype.ext (hf (congrArg Subtype.val h)))
  have := mem_centralizer_singleton_iff.1 c.2
  rw [mem_centralizer_singleton_iff, ← map_mul, ← map_mul, this]

theorem F4_odd_17 : ∀ y : adjointGroup Tag.F4 (ZMod 2), orderOf y = 17 →
    ¬ 2 ∣ Nat.card (centralizer ({y} : Set _)) := by
  intro y hy hd
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hp2 : ¬ 17 ^ 2 ∣ Nat.card stdGroup := by rw [card_stdGroup]; norm_num
  have hle := F4_cent_le 17 17 hp2 _ StdOdd.Cert.orderOf_rep17 StdOdd.Cert.card_centralizer_rep17 y hy
  have h17 : 17 ∣ Nat.card (centralizer ({y} : Set (adjointGroup Tag.F4 (ZMod 2)))) := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({y} : Set _))
      (mem_centralizer_singleton_iff.2 (rfl : y * y = y * y))
    rwa [hy] at this
  have := Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hd h17)
  omega

theorem F4_cent_13 : ∀ y : adjointGroup Tag.F4 (ZMod 2), orderOf y = 13 →
    Nat.card (centralizer ({y} : Set _)) ≤ 13 := by
  intro y hy
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hp2 : ¬ 13 ^ 2 ∣ Nat.card stdGroup := by rw [card_stdGroup]; norm_num
  exact F4_cent_le 13 13 hp2 _ StdOdd.Cert.orderOf_rep13 StdOdd.Cert.card_centralizer_rep13 y hy

theorem F4_odd_13 : ∀ y : adjointGroup Tag.F4 (ZMod 2), orderOf y = 13 →
    ¬ 2 ∣ Nat.card (centralizer ({y} : Set _)) := by
  intro y hy hd
  have hle := F4_cent_13 y hy
  have h13 : 13 ∣ Nat.card (centralizer ({y} : Set (adjointGroup Tag.F4 (ZMod 2)))) := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({y} : Set _))
      (mem_centralizer_singleton_iff.2 (rfl : y * y = y * y))
    rwa [hy] at this
  have := Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hd h13)
  omega

theorem k_eq_zero_or_three_of_dvd_13 (k : Fin 4) (h : 13 ∣ babyCentOrder k) : k = 0 ∨ k = 3 := by
  fin_cases k
  · left; rfl
  · norm_num [babyCentOrder] at h
  · norm_num [babyCentOrder] at h
  · right; rfl

/-- generic: a `2^m`-subgroup `Q` of `C(z)` with a central involution `t` of `Q` -/
theorem exists_two_pow_central_invol {G : Type*} [Group G] [Finite G] (z : G) {m : ℕ} (hm : 0 < m)
    (h : 2 ^ m ∣ Nat.card (centralizer ({z} : Set G))) :
    ∃ Q : Subgroup G, Nat.card Q = 2 ^ m ∧ (∀ q ∈ Q, q * z = z * q) ∧
      ∃ t ∈ Q, orderOf t = 2 ∧ ∀ q ∈ Q, q * t = t * q := by
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := centralizer ({z} : Set G)) 2 h
  set Q : Subgroup G := K.map (centralizer ({z} : Set G)).subtype with hQdef
  have hQcard : Nat.card Q = 2 ^ m := by
    rw [hQdef, Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hK]
  have hQz : ∀ q ∈ Q, q * z = z * q := by
    intro q hq
    obtain ⟨c, -, rfl⟩ := hq
    exact Subgroup.mem_centralizer_singleton_iff.1 c.2
  obtain ⟨t, htQ, ht2, htc⟩ := exists_central_invol_pow Q m hm hQcard
  exact ⟨Q, hQcard, hQz, t, htQ, ht2, htc⟩

/-- a nontrivial `2`-subgroup of `C(z)` of order `2^m` and the class of its central involution -/
theorem two_pow_absurd {p : ℕ} (hp : p.Prime) (hp8 : 8 < p) (cap : ℕ) (hcap : cap < p * 2 ^ 4)
    (hk : ∀ k : Fin 4, p ∣ babyCentOrder k → k = 0 ∨ k = 3)
    (hF4 : ∀ y : adjointGroup Tag.F4 (ZMod 2), orderOf y = p →
      ¬ 2 ∣ Nat.card (centralizer ({y} : Set _)))
    (hc0 : ∀ {u x : B}, BabyInv 0 u → orderOf x = p → u * x = x * u →
      Nat.card (centralizer ({u} : Set B) ⊓ centralizer ({x} : Set B) : Subgroup B) ≤ cap)
    (z : B) (hz : orderOf z = p) {m : ℕ} (hm : 4 ≤ m)
    (h : 2 ^ m ∣ Nat.card (centralizer ({z} : Set B))) : False := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨Q, hQcard, hQz, t, htQ, ht2, htc⟩ := exists_two_pow_central_invol z (by omega) h
  have htz : t * z = z * t := hQz t htQ
  obtain ⟨k, hk'⟩ := CFSG.Monster.Existence.babyTableIII.1 t ht2
  have hzc : z ∈ Subgroup.centralizer ({t} : Set B) := by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact htz.symm
  have hd := Subgroup.orderOf_dvd_natCard _ hzc
  rw [hz, hk'.2] at hd
  rcases hk k hd with rfl | rfl
  · have hcap' := hc0 hk' hz htz
    set H : Subgroup B := centralizer ({t} : Set B) ⊓ centralizer ({z} : Set B) with hH
    have hQH : Q ≤ H := fun q hq =>
      ⟨Subgroup.mem_centralizer_singleton_iff.2 (htc q hq),
        Subgroup.mem_centralizer_singleton_iff.2 (hQz q hq)⟩
    have h2 : 2 ^ m ∣ Nat.card H := hQcard ▸ Subgroup.card_dvd_of_le hQH
    have hzH : z ∈ H := ⟨Subgroup.mem_centralizer_singleton_iff.2 htz.symm,
      Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
    have hp' : p ∣ Nat.card H := by
      have := Subgroup.orderOf_dvd_natCard H hzH
      rwa [hz] at this
    have hcop : Nat.Coprime (2 ^ m) p := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
    have := Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd h2 hp')
    have h16 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have : p * 2 ^ 4 ≤ 2 ^ m * p := by nlinarith
    omega
  · exact class3_no_two_pow hp hp8 hF4 hk' hz htz Q hm hQcard (fun q hq => htc q hq) hQz

theorem B17_tight_two_proved (z : B) (hz : orderOf z = 17) :
    ¬ 2 ^ 4 ∣ Nat.card (centralizer ({z} : Set B)) := fun h =>
  two_pow_absurd (p := 17) (by norm_num) (by norm_num) 68 (by norm_num)
    k_eq_zero_or_three_of_dvd_17 F4_odd_17 (fun hu hx hux => capB_17 hu hx hux) z hz (by norm_num) h

theorem B13_two_part_proved (z : B) (hz : orderOf z = 13) :
    ¬ 2 ^ 7 ∣ Nat.card (centralizer ({z} : Set B)) := fun h =>
  two_pow_absurd (p := 13) (by norm_num) (by norm_num) 52 (by norm_num)
    k_eq_zero_or_three_of_dvd_13 F4_odd_13 (fun hu hx hux => cap13_baby hu hx hux) z hz (by norm_num) h

end CFSG.LeanEval.Ore.BP
