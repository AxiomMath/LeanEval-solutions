module

public import LeanEval.Ore.Sporadic.B.Primes.CycTwo

/-!
# `C(t) = ⟨t⟩ × 2` without an explicit involution (`p = 19`)

`two_data_of_w`: from `t` of order `p`, `x t x⁻¹ = t ^ a` with `a` a primitive root mod `p`,
`|C(t)| ≤ 2p` and **one** commutator `w` of order `2p` with `w² ∈ ⟨t⟩`, the involution `z := w ^ p`
satisfies the hypotheses of `cyc_cover_two`: `z` commutes with `t` and `x`, and `t z` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- Produce the involution `z = w ^ p` with the hypotheses of `cyc_cover_two` from one commutator `w`
of order `2p`. -/
theorem two_data_of_w [Finite G] {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t x w : G}
    (ht : orderOf t = p) (hx : x * t * x⁻¹ = t ^ a) (ha : a.Coprime p)
    (hprim : ∀ m, m < p → 0 < m → ∃ j, j < p ∧ (a ^ j * m) % p = 1)
    (hw : orderOf w = 2 * p) (hw2 : w ^ 2 ∈ Subgroup.zpowers t) (hwc : w ∈ commutatorSet G)
    (hcard : Nat.card (Subgroup.centralizer ({t} : Set G)) ≤ 2 * p) :
    ∃ z : G, z * z = 1 ∧ z ≠ 1 ∧ z * t = t * z ∧ x * z = z * x ∧ t * z ∈ commutatorSet G := by
  have hp1 := hp.one_lt
  have hodd : Odd p := hp.odd_of_ne_two hp2
  -- `⟨w²⟩ = ⟨t⟩`
  have hw2o : orderOf (w ^ 2) = p := by
    rw [orderOf_pow' w two_ne_zero, hw, Nat.gcd_mul_right_left]; omega
  have hz2 : Subgroup.zpowers (w ^ 2) = Subgroup.zpowers t :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hw2)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, ht, hw2o])
  have htw : t ∈ Subgroup.zpowers w := by
    have : t ∈ Subgroup.zpowers (w ^ 2) := hz2 ▸ Subgroup.mem_zpowers t
    exact Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers w 2) this
  have hcomm : ∀ y ∈ Subgroup.zpowers w, y * t = t * y := by
    intro y hy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 htw
    rw [← hn, ← zpow_add, ← zpow_add, add_comm]
  -- `C(t) = ⟨w⟩`
  have hCw : Subgroup.centralizer ({t} : Set G) = Subgroup.zpowers w := by
    have hle : Subgroup.zpowers w ≤ Subgroup.centralizer ({t} : Set G) := by
      intro y hy
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact hcomm y hy
    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hw]; exact hcard)).symm
  set z := w ^ p with hzdef
  have hzz : z * z = 1 := by
    rw [hzdef, ← pow_add, show p + p = orderOf w by omega, pow_orderOf_eq_one]
  have hz1 : z ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hw] at this
    exact absurd (Nat.le_of_dvd hp.pos this) (by omega)
  have hzt : z * t = t * z := hcomm z (Subgroup.npow_mem_zpowers w p)
  -- the involutions of `⟨w⟩`
  have huniq : ∀ y ∈ Subgroup.zpowers w, y * y = 1 → y ≠ 1 → y = z := by
    intro y hy hyy hy1
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have h2m : (2 * p : ℤ) ∣ 2 * m := by
      have h := orderOf_dvd_iff_zpow_eq_one.2 (show w ^ (2 * m) = 1 by rw [two_mul, zpow_add, hyy])
      rw [hw] at h
      exact_mod_cast h
    have hpm : (p : ℤ) ∣ m := by
      obtain ⟨c, hc⟩ := h2m
      exact ⟨c, by linarith⟩
    obtain ⟨c, rfl⟩ := hpm
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · exfalso; apply hy1
      obtain ⟨d, rfl⟩ := Int.dvd_of_emod_eq_zero hc
      rw [show ((p : ℤ) * (2 * d)) = (orderOf w : ℤ) * d by rw [hw]; push_cast; ring, zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow]
    · have : c = 2 * (c / 2) + 1 := by omega
      rw [this, show (p : ℤ) * (2 * (c / 2) + 1) = (orderOf w : ℤ) * (c / 2) + p by rw [hw]; push_cast; ring,
        zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
  -- `x` normalises `C(t)`, hence fixes `z`
  have hxz : x * z = z * x := by
    have hmem : x * z * x⁻¹ ∈ Subgroup.zpowers w := by
      rw [← hCw, Subgroup.mem_centralizer_singleton_iff]
      have hta : t ∈ Subgroup.zpowers (t ^ a) := by
        have := (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers t a))
          (by rw [Nat.card_zpowers, Nat.card_zpowers, (Nat.Coprime.orderOf_pow (by rw [ht]; exact ha.symm))]))
        exact this ▸ Subgroup.mem_zpowers t
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hta
      have hzta : (x * z * x⁻¹) * t ^ a = t ^ a * (x * z * x⁻¹) := by
        rw [← hx]
        calc x * z * x⁻¹ * (x * t * x⁻¹) = x * (z * t) * x⁻¹ := by group
          _ = x * (t * z) * x⁻¹ := by rw [hzt]
          _ = x * t * x⁻¹ * (x * z * x⁻¹) := by group
      rw [← hn]
      exact ((Commute.zpow_right (show Commute (x * z * x⁻¹) (t ^ a) from hzta) n).eq)
    have := huniq _ hmem (by
      calc x * z * x⁻¹ * (x * z * x⁻¹) = x * (z * z) * x⁻¹ := by group
        _ = 1 := by rw [hzz]; group)
      (by intro h; apply hz1; have := congrArg (fun y => x⁻¹ * y * x) h; simpa [mul_assoc] using this)
    calc x * z = x * z * x⁻¹ * x := by group
      _ = z * x := by rw [this]
  -- `w = t ^ b * z` with `p ∤ b`, then conjugate by a power of `x`
  obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 hw2
  have hwtz : w = (w ^ 2) ^ ((p + 1) / 2) * z := by
    rw [← pow_mul, hzdef, ← pow_add]
    rw [show 2 * ((p + 1) / 2) + p = 2 * p + 1 by obtain ⟨r, hr⟩ := hodd; omega, pow_succ, ← hw,
      pow_orderOf_eq_one, one_mul]
  have hb : ∃ b : ℕ, w = t ^ b * z ∧ 0 < b % p := by
    have hmem : (w ^ 2) ^ ((p + 1) / 2) ∈ Subgroup.zpowers t :=
      Subgroup.pow_mem _ hw2 _
    obtain ⟨b, hb⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hmem)
    refine ⟨b, by rw [hwtz, ← hb], ?_⟩
    rcases Nat.eq_zero_or_pos (b % p) with h0 | h0
    · exfalso
      have : t ^ b = 1 := by
        rw [← Nat.mod_add_div b p, pow_add, h0, pow_zero, one_mul, pow_mul, ← ht, pow_orderOf_eq_one,
          one_pow]
      have hwz : w = z := by rw [hwtz, ← hb, this, one_mul]
      have := orderOf_dvd_of_pow_eq_one (show w ^ 2 = 1 by rw [pow_two]; nth_rw 1 [hwz]; rw [hwz]; exact hzz)
      rw [hw] at this
      have := Nat.le_of_dvd two_pos this
      omega
    · exact h0
  obtain ⟨b, hwb, hb0⟩ := hb
  obtain ⟨j, -, hj⟩ := hprim (b % p) (Nat.mod_lt _ hp.pos) hb0
  refine ⟨z, hzz, hz1, hzt, hxz, ?_⟩
  have hxj : x ^ j * w * (x ^ j)⁻¹ = t * z := by
    have h1 : x ^ j * t ^ b * (x ^ j)⁻¹ = t := by
      rw [← conj_pow, conj_pow_pow_eq hx j, ← pow_mul]
      conv_rhs => rw [← pow_one t]
      rw [pow_eq_pow_iff_modEq, ht]
      show (a ^ j * b) % p = 1 % p
      rw [Nat.mod_eq_of_lt hp1, ← hj, Nat.mul_mod, Nat.mul_mod (a ^ j) (b % p), Nat.mod_mod]
    have h2 : x ^ j * z * (x ^ j)⁻¹ = z := by
      rw [((show Commute x z from hxz).pow_left j).eq]; group
    calc x ^ j * w * (x ^ j)⁻¹ = (x ^ j * t ^ b * (x ^ j)⁻¹) * (x ^ j * z * (x ^ j)⁻¹) := by
          rw [hwb]; group
      _ = t * z := by rw [h1, h2]
  rw [← hxj]
  exact conj_mem_commutatorSet' hwc

end CFSG.LeanEval.Ore
