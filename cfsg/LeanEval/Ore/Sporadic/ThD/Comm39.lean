module

public import LeanEval.Ore.Sporadic.ThD.Cover
public import LeanEval.Ore.Sporadic.ThD.Order39
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Th, Ore: elements of order 39 are commutators

Let `r` have order 39, `v = r³` (order 13), `u = r^13` (order 3).  By `cover_exact`, `u` is in class `3A`
(the only class of order 3 whose centraliser order is divisible by 13), `|C(u)| = 12737088`.  If all of
`N(⟨v⟩)` (order 468) centralised `u`, the Sylow-13 count in `C(u)` would be `12737088/468 = 27216 ≡ 7 mod 13`,
contradicting Sylow.  So some `x ∈ N(⟨v⟩)` inverts `u`; it does not centralise `v`, and `x r x⁻¹ = r^k` with
`k ≡ 2 mod 3`, `k ≡ m ≢ 1 mod 13`; `k - 1` is a unit modulo 39, so `r` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open Subgroup

set_option maxRecDepth 100000

/-- Sylow count in `C(3A)`: the normaliser of a subgroup of order 13 does not have order 468 -/
theorem normalizer_card_ne {H : Type*} [Group H] [Finite H] (hH : Nat.card H = 12737088)
    (v : H) (hv : orderOf v = 13) : Nat.card (normalizer (zpowers v : Set H)) ≠ 468 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hfac : (Nat.card H).factorization 13 = 1 := by
    rw [hH, show (12737088 : ℕ) = 13 * 979776 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self (by norm_num), Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  let Q : Sylow 13 H := Sylow.ofCard (zpowers v) (by rw [Nat.card_zpowers, hv, hfac, pow_one])
  have hmod := card_sylow_modEq_one 13 H
  have hidx : Nat.card (Sylow 13 H) = (normalizer (zpowers v : Set H)).index :=
    Q.card_eq_index_normalizer
  have hmul := Subgroup.card_mul_index (normalizer (zpowers v : Set H))
  intro h468
  rw [h468, hH] at hmul
  have hi : (normalizer (zpowers v : Set H)).index = 27216 := by omega
  rw [hidx, hi] at hmod
  unfold Nat.ModEq at hmod
  omega

theorem exists_inverting_aux {G : Type*} [Group G] [Finite G] (u v : G) (hcomm : Commute v u)
    (hv : orderOf v = 13) (hCu : Nat.card (centralizer ({u} : Set G)) = 12737088)
    (hN : Nat.card (normalizer (zpowers v : Set G)) = 468) :
    ∃ x ∈ normalizer (zpowers v : Set G), x * u * x⁻¹ ≠ u := by
  classical
  by_contra hcon
  push Not at hcon
  set H : Subgroup G := centralizer ({u} : Set G) with hH
  have hvH : v ∈ H := by rw [hH, mem_centralizer_singleton_iff]; exact hcomm.eq
  set v' : H := ⟨v, hvH⟩ with hv'
  have hv'ord : orderOf v' = 13 := by rw [hv', Subgroup.orderOf_mk]; exact hv
  have key : ∀ y : H, y ∈ zpowers v' ↔ (y : G) ∈ zpowers v := by
    intro y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp [hv']⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      ext
      simpa [hv'] using hn
  have hup : ∀ x ∈ normalizer (zpowers v : Set G), x ∈ H := by
    intro x hx
    rw [hH, mem_centralizer_singleton_iff]
    have := hcon x hx
    exact (mul_inv_eq_iff_eq_mul.1 this)
  have h1 : Nat.card (normalizer (zpowers v : Set G)) ≤ Nat.card (normalizer (zpowers v' : Set H)) := by
    refine Nat.card_le_card_of_injective
      (fun x => ⟨⟨x.1, hup x.1 x.2⟩, ?_⟩) ?_
    · rw [mem_normalizer_iff]
      intro y
      rw [key, key]
      exact mem_normalizer_iff.1 x.2 (y : G)
    · intro a b hab
      apply Subtype.ext
      simpa using congrArg (fun z : normalizer (zpowers v' : Set H) => (z.1 : G)) hab
  have h2 : Nat.card (normalizer (zpowers v' : Set H)) ≤ Nat.card (normalizer (zpowers v : Set G)) := by
    refine Nat.card_le_card_of_injective (fun z => ⟨(z.1 : G), ?_⟩) ?_
    · apply mem_normalizer_zpowers
      have := (mem_normalizer_iff.1 z.2 v').1 (mem_zpowers v')
      have h3 := (key _).1 this
      simpa [hv'] using h3
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      simpa using congrArg (fun z : normalizer (zpowers v : Set G) => (z : G)) hab
  have hHcard : Nat.card H = 12737088 := hCu
  exact normalizer_card_ne hHcard v' hv'ord (by omega)

theorem isUnit_of_not_dvd (k : ℤ) (h3 : ¬ (3 : ℤ) ∣ k) (h13 : ¬ (13 : ℤ) ∣ k) :
    IsUnit ((k : ℤ) : ZMod 39) := by
  have key : ∀ a : ZMod 39, ¬ 3 ∣ a.val → ¬ 13 ∣ a.val → ∃ b : ZMod 39, a * b = 1 := by decide
  have hv : (((k : ℤ) : ZMod 39).val : ℤ) = k % 39 := ZMod.val_intCast k
  obtain ⟨b, hb⟩ := key ((k : ℤ) : ZMod 39) (by omega) (by omega)
  exact ⟨Units.mkOfMulEqOne _ b hb, rfl⟩

/-- the group-level core: an element `x` of `N(⟨r³⟩)` not centralising `r^13` shows `r ~ r^k`, `k - 1` a unit -/
theorem comm39_core {G : Type*} [Group G] [Finite G] (r : G) (hr : orderOf r = 39)
    (hv : orderOf (r ^ 3) = 13) (hC : Nat.card (centralizer ({r ^ 3} : Set G)) = 39)
    (x : G) (hxN : x ∈ normalizer (zpowers (r ^ 3) : Set G)) (hxu : x * r ^ 13 * x⁻¹ ≠ r ^ 13) :
    r ∈ commutatorSet G := by
  classical
  set v := r ^ 3 with hvdef
  have hRle : zpowers r ≤ centralizer ({v} : Set G) := by
    rw [zpowers_le]
    rw [mem_centralizer_singleton_iff]
    exact ((Commute.refl r).pow_right 3).eq
  have hRcard : Nat.card (zpowers r) = 39 := by rw [Nat.card_zpowers, hr]
  have hCv : zpowers r = centralizer ({v} : Set G) :=
    Subgroup.eq_of_le_of_card_ge hRle (by rw [hRcard, hC])
  -- `x v x⁻¹` generates `⟨v⟩`
  have hxv : x * v * x⁻¹ ∈ zpowers v := (mem_normalizer_iff.1 hxN v).1 (mem_zpowers v)
  have hxvord : orderOf (x * v * x⁻¹) = 13 := by
    rw [← hv]
    exact (orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective v)
  have hgen : zpowers (x * v * x⁻¹) = zpowers v := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [zpowers_le]; exact hxv
    · rw [Nat.card_zpowers, Nat.card_zpowers, hxvord, hv]
  have hvmem : v ∈ zpowers (x * v * x⁻¹) := by rw [hgen]; exact mem_zpowers v
  -- `x r x⁻¹` lies in `C(v) = ⟨r⟩`
  have hcomm : Commute (x * r * x⁻¹) (x * v * x⁻¹) := by
    have h0 : Commute r v := (Commute.refl r).pow_right 3
    have := h0.map (MulAut.conj x).toMonoidHom
    simpa [MulAut.conj_apply] using this
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hvmem
  have hcommv : Commute (x * r * x⁻¹) v := by rw [← hm]; exact hcomm.zpow_right m
  have hyC : x * r * x⁻¹ ∈ centralizer ({v} : Set G) := by
    rw [mem_centralizer_singleton_iff]; exact hcommv
  rw [← hCv] at hyC
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hyC
  have hxk : x * r * x⁻¹ = r ^ k := hk.symm
  have h3 : ¬ (3 : ℤ) ∣ (k - 1) := by
    intro hd
    apply hxu
    rw [← conj_pow, hxk, ← zpow_natCast, ← zpow_mul, ← zpow_natCast r 13]
    rw [zpow_eq_zpow_iff_modEq, hr]
    unfold Int.ModEq
    push_cast
    omega
  have h13 : ¬ (13 : ℤ) ∣ (k - 1) := by
    intro hd
    have hxv' : x * v * x⁻¹ = v := by
      rw [hvdef, ← conj_pow, hxk, ← zpow_natCast, ← zpow_mul, ← zpow_natCast r 3]
      rw [zpow_eq_zpow_iff_modEq, hr]
      unfold Int.ModEq
      push_cast
      omega
    have hxC : x ∈ centralizer ({v} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      exact mul_inv_eq_iff_eq_mul.1 hxv'
    rw [← hCv] at hxC
    obtain ⟨c, hc⟩ := mem_zpowers_iff.1 hxC
    apply hxu
    rw [← hc]
    have : Commute (r ^ c) (r ^ 13) := (Commute.refl r).zpow_left c |>.pow_right 13
    rw [this.eq]; group
  have hk' : IsUnit (((k - 1 : ℤ)) : ZMod (orderOf r)) := by
    rw [hr]; exact isUnit_of_not_dvd _ h3 h13
  exact mem_commutatorSet_of_conj_zpow x k hxk hk' (by rw [hr]; norm_num)

theorem dvd_card_cent_pow13 {G : Type*} [Group G] [Finite G] (r : G) (hv : orderOf (r ^ 3) = 13) :
    13 ∣ Nat.card (centralizer ({r ^ 13} : Set G)) := by
  have hcomm : Commute (r ^ 3) (r ^ 13) := (Commute.refl r).pow_pow 3 13
  have hmem : r ^ 3 ∈ centralizer ({r ^ 13} : Set G) := by
    rw [mem_centralizer_singleton_iff]; exact hcomm.eq
  have := Subgroup.orderOf_dvd_natCard _ hmem
  rwa [hv] at this

theorem comm_order39_of {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 90745943887872000)
    (hC13 : ∀ z : G, orderOf z = 13 → Nat.card (centralizer ({z} : Set G)) ≤ 39)
    (r : G) (hr : orderOf r = 39)
    (hCu : Nat.card (centralizer ({r ^ 13} : Set G)) = 12737088) : r ∈ commutatorSet G := by
  have hv : orderOf (r ^ 3) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hr]; norm_num
  have hdata := sylow13_data hG (r ^ 3) hv (hC13 _ hv)
  have hcomm : Commute (r ^ 3) (r ^ 13) := (Commute.refl r).pow_pow 3 13
  obtain ⟨x, hxN, hxu⟩ := exists_inverting_aux (r ^ 13) (r ^ 3) hcomm hv hCu hdata.2
  exact comm39_core r hr hv hdata.1 x hxN hxu

/-- every element of order 39 of `Th` is a commutator -/
theorem comm_order39 (r : ThG) (hr : orderOf r = 39) : r ∈ commutatorSet ThG := by
  haveI := finite_thG
  have hv : orderOf (r ^ 3) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hr]; norm_num
  have hu : orderOf (r ^ 13) = 3 := by
    rw [orderOf_pow' _ (by norm_num), hr]; norm_num
  refine comm_order39_of card_thG (fun z hz => card_cent_13_le z hz) r hr ?_
  obtain ⟨j, hj⟩ := reps_cover (r ^ 13)
  have hoj : ord j = 3 := by rw [← reps_order j, ← orderOf_eq_of_isConj hj, hu]
  have hcj : Nat.card (centralizer ({r ^ 13} : Set ThG)) = cc j := by
    rw [CFSG.Sporadic.Th.Kernel.card_centralizer_conj hj, reps_exact]
  have hd := dvd_card_cent_pow13 r hv
  rw [hcj] at hd ⊢
  have key : ∀ j : Fin 48, ord j = 3 → 13 ∣ cc j → cc j = 12737088 := by decide +kernel
  exact key j hoj hd

end CFSG.LeanEval.Ore.ThD
