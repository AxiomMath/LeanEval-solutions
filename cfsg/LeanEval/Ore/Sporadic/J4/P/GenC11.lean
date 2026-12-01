module

public import LeanEval.Ore.Sporadic.J4.P.GenSyl
public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Generic: every element of `C(t)` with `t ∈ ⟨g⟩` is a commutator (`|C(t)| = 242`, `t` of order 11)
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open Subgroup CFSG.LeanEval.Ore

variable {G : Type*} [Group G] [Finite G]

theorem conj_pow_of_conj {t q : G} {a : ℕ} (hq : q * t * q⁻¹ = t ^ a) (m : ℕ) :
    q ^ m * t * (q ^ m)⁻¹ = t ^ (a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : q ^ (m + 1) * t * (q ^ (m + 1))⁻¹ = q * (q ^ m * t * (q ^ m)⁻¹) * q⁻¹ := by
      rw [pow_succ', mul_inv_rev]; group
    have h2 : q * t ^ (a ^ m) * q⁻¹ = (q * t * q⁻¹) ^ (a ^ m) := (conj_pow).symm
    rw [h1, ih, h2, hq, ← pow_mul, pow_succ, mul_comm]

theorem tpow_u0_mem {t u0 q : G} (ht : orderOf t = 11)
    (hC : Nat.card (centralizer ({t} : Set G)) = 242)
    (h0 : u0 * u0 = 1) (h0n : u0 ≠ 1) (hc0 : t * u0 = u0 * t) (hq : q * t * q⁻¹ = t ^ 2)
    (hw : t * u0 ∈ commutatorSet G) (a : ℕ) (ha : ¬ 11 ∣ a) :
    t ^ a * u0 ∈ commutatorSet G := by
  have hsurj : ∀ r : ℕ, r < 11 → r ≠ 0 → ∃ m < 10, 2 ^ m % 11 = r := by decide
  obtain ⟨m, hm10, hm⟩ := hsurj (a % 11) (Nat.mod_lt _ (by norm_num)) (fun h => ha (Nat.dvd_of_mod_eq_zero h))
  have hta : t ^ a = t ^ (2 ^ m) := by
    rw [← pow_mod_orderOf t a, ← pow_mod_orderOf t (2 ^ m), ht, hm]
  have hconj : q ^ m * t * (q ^ m)⁻¹ = t ^ (2 ^ m) := conj_pow_of_conj hq m
  -- the inverse of `2^m` modulo 11
  have hinv : (t ^ (2 ^ m)) ^ (2 ^ (10 - m)) = t := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hm10.le, ← pow_mod_orderOf, ht]
    norm_num
  set u0' := q ^ m * u0 * (q ^ m)⁻¹ with hu0'
  have h1 : u0' * u0' = 1 := by
    calc u0' * u0' = q ^ m * (u0 * u0) * (q ^ m)⁻¹ := by rw [hu0']; group
      _ = 1 := by rw [h0]; group
  have h1n : u0' ≠ 1 := by
    intro h
    apply h0n
    calc u0 = (q ^ m)⁻¹ * u0' * q ^ m := by rw [hu0']; group
      _ = 1 := by rw [h]; group
  have hcomm' : Commute (t ^ (2 ^ m)) u0' := by
    have : t ^ (2 ^ m) * u0' = u0' * t ^ (2 ^ m) := by
      rw [← hconj, hu0']
      calc q ^ m * t * (q ^ m)⁻¹ * (q ^ m * u0 * (q ^ m)⁻¹) = q ^ m * (t * u0) * (q ^ m)⁻¹ := by
            group
        _ = q ^ m * (u0 * t) * (q ^ m)⁻¹ := by rw [hc0]
        _ = q ^ m * u0 * (q ^ m)⁻¹ * (q ^ m * t * (q ^ m)⁻¹) := by group
    exact this
  have hc1 : t * u0' = u0' * t := by
    have := (hcomm'.pow_left (2 ^ (10 - m))).eq
    rwa [hinv] at this
  obtain ⟨x, hxt, hxu⟩ := involutions_conj_in_cent hC h0 h0n hc0 h1 h1n hc1
  have hy : q ^ m * (t * u0) * (q ^ m)⁻¹ ∈ commutatorSet G := conj_mem_commutatorSet hw _
  have hy2 : q ^ m * (t * u0) * (q ^ m)⁻¹ = t ^ (2 ^ m) * u0' := by
    rw [hu0', ← hconj]; group
  have hx2 : x * t ^ (2 ^ m) = t ^ (2 ^ m) * x := (Commute.pow_right (show Commute x t from hxt) _).eq
  have hz : x⁻¹ * (t ^ (2 ^ m) * u0') * x = t ^ (2 ^ m) * u0 := by
    rw [← hxu]
    calc x⁻¹ * (t ^ (2 ^ m) * (x * u0 * x⁻¹)) * x = (x⁻¹ * t ^ (2 ^ m) * x) * u0 := by group
      _ = t ^ (2 ^ m) * u0 := by
          have : x⁻¹ * t ^ (2 ^ m) * x = t ^ (2 ^ m) := by
            rw [mul_assoc, ← hx2]; group
          rw [this]
  rw [hta, ← hz, ← hy2]
  simpa using conj_mem_commutatorSet hy x⁻¹

theorem cent_comm_11 {t u0 q : G} (ht : orderOf t = 11)
    (hC : Nat.card (centralizer ({t} : Set G)) = 242)
    (h0 : u0 * u0 = 1) (h0n : u0 ≠ 1) (hc0 : t * u0 = u0 * t) (hq : q * t * q⁻¹ = t ^ 2)
    (hexp : ∀ g : G, orderOf g ≠ 121) (hw : t * u0 ∈ commutatorSet G) :
    ∀ g ∈ centralizer ({t} : Set G), t ∈ zpowers g → g ∈ commutatorSet G := by
  intro g hg htg
  have hpos : 0 < orderOf g := orderOf_pos g
  have hdvd : orderOf g ∣ 242 := by
    have h1 := orderOf_dvd_natCard (⟨g, hg⟩ : centralizer ({t} : Set G))
    rw [Subgroup.orderOf_mk, hC] at h1
    exact h1
  have h11 : 11 ∣ orderOf g := ht ▸ orderOf_dvd_of_mem_zpowers htg
  have hcases : orderOf g = 11 ∨ orderOf g = 22 ∨ orderOf g = 121 ∨ orderOf g = 242 := by
    have hd : orderOf g ∈ Nat.divisors 242 := Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
    have : Nat.divisors 242 = {1, 2, 11, 22, 121, 242} := by decide
    rw [this] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  rcases hcases with h | h | h | h
  · -- order 11: `g ∈ ⟨t⟩`
    have hle : zpowers t ≤ zpowers g := (zpowers_le).2 htg
    have heq : zpowers t = zpowers g := by
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [Nat.card_zpowers, Nat.card_zpowers, h, ht]
    have hgt : g ∈ zpowers t := heq ▸ mem_zpowers g
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hgt
    refine mem_commutatorSet_of_conj_sq' q ?_ hpos
    have h1 : q * t ^ k * q⁻¹ = (q * t * q⁻¹) ^ k := conj_zpow.symm
    rw [h1, hq, ← zpow_natCast t 2, ← zpow_natCast (t ^ k) 2, ← _root_.zpow_mul, ← _root_.zpow_mul,
      mul_comm]
  · -- order 22
    have htpow : t ^ 11 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
    have hg22 : g ^ 22 = 1 := by rw [← h]; exact pow_orderOf_eq_one g
    have ht1 : t ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at ht; omega
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 htg
    have hdz : ∀ k : ℤ, g ^ k = 1 ↔ (22 : ℤ) ∣ k := by
      intro k
      have := orderOf_dvd_iff_zpow_eq_one (x := g) (i := k)
      rw [h] at this
      exact_mod_cast this.symm
    have h2m : (2 : ℤ) ∣ m := by
      have h1 : g ^ (m * 11) = 1 := by
        rw [zpow_mul, hm]; exact_mod_cast htpow
      have := (hdz _).1 h1
      omega
    obtain ⟨m', rfl⟩ := h2m
    have h11m' : ¬ (11 : ℤ) ∣ m' := by
      rintro ⟨c, hc⟩
      apply ht1
      rw [← hm, hc]
      exact (hdz _).2 ⟨c, by ring⟩
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hne : ((m' : ℤ) : ZMod 11) ≠ 0 := fun hh =>
      h11m' ((ZMod.intCast_zmod_eq_zero_iff_dvd m' 11).1 hh)
    obtain ⟨v, hv1, hv2⟩ : ∃ v : ℤ, (11 : ℤ) ∣ v * m' - 1 ∧ ¬ (11 : ℤ) ∣ v := by
      refine ⟨m' ^ 9, ?_, ?_⟩
      · have hz : (((m' ^ 9 * m' - 1 : ℤ)) : ZMod 11) = 0 := by
          push_cast
          have h10 := ZMod.pow_card_sub_one_eq_one hne
          have e : (m' : ZMod 11) ^ 9 * m' = (m' : ZMod 11) ^ (11 - 1) := by
            norm_num; ring
          rw [e, h10]; simp
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).1 hz
      · intro hd
        have hp : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
        exact h11m' (hp.dvd_of_dvd_pow hd)
    obtain ⟨w, hww⟩ := hv1
    have hg2 : g ^ (2 : ℤ) = t ^ v := by
      rw [← hm, ← zpow_mul]
      have e : (2 : ℤ) * m' * v = 2 + 22 * w := by linarith
      have hgw : g ^ (22 * w) = 1 := (hdz _).2 ⟨w, rfl⟩
      rw [e, zpow_add, hgw, mul_one]
    have hu2 : g ^ 11 * g ^ 11 = 1 := by rw [← pow_add]; exact hg22
    have hu1 : g ^ 11 ≠ 1 := fun h1 => by
      have := orderOf_dvd_of_pow_eq_one h1
      rw [h] at this; omega
    have huc : t * g ^ 11 = g ^ 11 * t := by
      rw [← hm]
      exact (((Commute.refl g).zpow_left (2 * m')).pow_right 11).eq
    have hgt : g = t ^ (6 * v) * g ^ 11 := by
      have e1 : t ^ (6 * v) = g ^ 12 := by
        rw [show 6 * v = v * 6 by ring, zpow_mul, ← hg2]
        rw [← zpow_mul]
        have : (g ^ (2 * 6 : ℤ)) = g ^ 12 := by norm_cast
        simpa using this
      rw [e1, ← pow_add]
      have : g ^ 23 = g := by
        calc g ^ 23 = g ^ 22 * g := by rw [← pow_succ]
          _ = g := by rw [hg22, one_mul]
      exact this.symm
    -- the natural-number exponent
    have hmod : t ^ (6 * v) = t ^ ((6 * v % 11).toNat) := by
      have h1 := zpow_mod_orderOf t (6 * v)
      rw [ht] at h1
      rw [← h1]
      have hnn : 0 ≤ 6 * v % 11 := Int.emod_nonneg _ (by norm_num)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      norm_cast
    have hndvd : ¬ 11 ∣ (6 * v % 11).toNat := by
      intro hd
      have hnn : 0 ≤ 6 * v % 11 := Int.emod_nonneg _ (by norm_num)
      have : (11 : ℤ) ∣ ((6 * v % 11).toNat : ℤ) := by exact_mod_cast hd
      rw [Int.toNat_of_nonneg hnn] at this
      omega
    obtain ⟨x, hxt, hxu⟩ := involutions_conj_in_cent hC h0 h0n hc0 hu2 hu1 huc
    have hmem := tpow_u0_mem ht hC h0 h0n hc0 hq hw _ hndvd
    have hx2 : x * t ^ ((6 * v % 11).toNat) = t ^ ((6 * v % 11).toNat) * x :=
      (Commute.pow_right (show Commute x t from hxt) _).eq
    have hfin : g = x * (t ^ ((6 * v % 11).toNat) * u0) * x⁻¹ := by
      calc g = t ^ ((6 * v % 11).toNat) * g ^ 11 := by rw [← hmod]; exact hgt
        _ = t ^ ((6 * v % 11).toNat) * (x * u0 * x⁻¹) := by rw [hxu]
        _ = x * (t ^ ((6 * v % 11).toNat) * u0) * x⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, ← hx2]; group
    rw [hfin]
    exact conj_mem_commutatorSet hmem x
  · exact absurd h (hexp g)
  · exact absurd (by rw [orderOf_pow_of_dvd (by norm_num) (by rw [h]; norm_num), h]) (hexp (g ^ 2))

end CFSG.LeanEval.Ore.J4P
