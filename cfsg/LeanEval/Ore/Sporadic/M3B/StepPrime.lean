module

public import LeanEval.Ore.Sporadic.M3B.Orbit
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Int

public section

namespace CFSG.LeanEval.Ore.M3B

open MulAction

variable {C : Type*} [Group C]

/-- Generic unique-fixed-point criterion for `⟨y⟩`, `y` of prime order `p` in `H`:
the centraliser of `y` lies in `H`, `y` is rational in `H`, and every `C`-conjugate of `y`
lying in `H` is `H`-conjugate to a generator of `⟨y⟩`. -/
theorem fixUniqueSub_zpowers {H : Subgroup C} {y : C} {p : ℕ} (hp : p.Prime)
    (hy : orderOf y = p)
    (hC : Subgroup.centralizer {y} ≤ H)
    (hrat : ∀ k : ℤ, ¬ (p : ℤ) ∣ k → ∃ h ∈ H, h * y * h⁻¹ = y ^ k)
    (hfus : ∀ c : C, c⁻¹ * y * c ∈ H →
      ∃ h ∈ H, ∃ k : ℤ, ¬ (p : ℤ) ∣ k ∧ h * (c⁻¹ * y * c) * h⁻¹ = y ^ k) :
    FixUniqueSub H (Subgroup.zpowers y) := by
  have hy1 : y ≠ 1 := by
    intro h; rw [h, orderOf_one] at hy; exact hp.one_lt.ne hy
  -- exponent coprimality
  have hcop : ∀ (z : C) (j : ℤ), z = y ^ j → z ≠ 1 → ¬ (p : ℤ) ∣ j := by
    intro z j hz hz1 hd
    apply hz1
    rw [hz]
    obtain ⟨m, rfl⟩ := hd
    rw [zpow_mul, ← hy, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  apply fixUniqueSub_of_normalizer
  · intro g hg
    have h1 : g * y * g⁻¹ ∈ Subgroup.zpowers y := by
      have := (Subgroup.mem_normalizer_iff.mp hg) y
      exact this.mp (Subgroup.mem_zpowers y)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h1
    have hne : g * y * g⁻¹ ≠ 1 := by
      intro h; apply hy1
      have : g * y * g⁻¹ = 1 := h
      simpa [mul_inv_eq_one] using this
    obtain ⟨h, hh, he⟩ := hrat j (hcop _ j hj.symm hne)
    have hc : g⁻¹ * h ∈ Subgroup.centralizer {y} := by
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      have e : g * y * g⁻¹ = h * y * h⁻¹ := by rw [he, hj]
      calc y * (g⁻¹ * h) = g⁻¹ * (g * y * g⁻¹) * h := by group
        _ = g⁻¹ * (h * y * h⁻¹) * h := by rw [e]
        _ = g⁻¹ * h * y := by group
    have := hC hc
    have := H.mul_mem hh (H.inv_mem this)
    simpa using this
  · intro a ha
    obtain ⟨h, hh, k, hk, he⟩ := hfus a (ha y (Subgroup.mem_zpowers y))
    refine ⟨h, hh, fun x => ?_⟩
    have hco : IsCoprime k (p : ℤ) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact ((Prime.coprime_iff_not_dvd hpz).mpr hk).symm
    obtain ⟨u, v, huv⟩ := hco
    have hconj : ∀ i : ℤ, h * (a⁻¹ * y ^ i * a) * h⁻¹ = y ^ (k * i) := by
      intro i
      have : h * (a⁻¹ * y ^ i * a) * h⁻¹ = (h * (a⁻¹ * y * a) * h⁻¹) ^ i := by
        simpa using map_zpow (MulAut.conj h * MulAut.conj a⁻¹) y i
      rw [this, he, ← zpow_mul]
    constructor
    · rintro hx
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [hconj]; exact Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩
    · intro hx
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hyp : y ^ (p : ℤ) = 1 := by
        rw [zpow_natCast, ← hy]; exact pow_orderOf_eq_one y
      have hy' : y ^ j = y ^ (k * (j * u)) := by
        have e : j = k * (j * u) + p * (j * v) := by
          linear_combination (-j) * huv
        conv_lhs => rw [e]
        rw [zpow_add, zpow_mul y (p : ℤ), hyp, one_zpow, mul_one]
      have hinj : h * (a⁻¹ * x * a) * h⁻¹ = h * (a⁻¹ * y ^ (j * u) * a) * h⁻¹ := by
        rw [← hj, hy', hconj]
      have h2 := mul_left_cancel (mul_right_cancel hinj)
      have h3 : x = y ^ (j * u) := by
        have := mul_left_cancel (mul_right_cancel h2)
        exact this
      rw [h3]; exact Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩

/-- `p ∣ index - 1` from the unique-fixed-point property of a subgroup of prime order `p`. -/
theorem prime_dvd_index_sub_one [Finite C] {H : Subgroup C} {y : C} {p : ℕ} (hp : p.Prime)
    (hy : orderOf y = p) (hyH : y ∈ H) (hF : FixUniqueSub H (Subgroup.zpowers y)) :
    p ∣ H.index - 1 := by
  have hR : Subgroup.zpowers y ≤ H := (Subgroup.zpowers_le).mpr hyH
  have hk : Nat.card (Subgroup.zpowers y) = p ^ 1 := by
    rw [Nat.card_zpowers, hy, pow_one]
  have := index_modEq_of_stab H (Subgroup.zpowers y) hp hR hk (Nat.zero_le 1) (j := 0) (by
    intro a ha
    have hd : Nat.card (stabilizer (Subgroup.zpowers y) (a : C ⧸ H)) ∣ p := by
      rw [← pow_one p, ← hk]; exact Subgroup.card_subgroup_dvd_card _
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · exact h1.le.trans (by norm_num)
    · exfalso; apply ha
      apply hF a
      intro z hz
      have hz' : (⟨z, hz⟩ : Subgroup.zpowers y) ∈ stabilizer (Subgroup.zpowers y) (a : C ⧸ H) := by
        have hcard : Nat.card (stabilizer (Subgroup.zpowers y) (a : C ⧸ H)) =
            Nat.card (Subgroup.zpowers y) := by rw [h1, hk, pow_one]
        have htop := Subgroup.eq_top_of_card_eq _ hcard
        rw [htop]; trivial
      have := (smul_quotient_mk_eq_iff z a H).mp (by simpa [Subgroup.smul_def] using hz')
      exact this)
  simpa using this

section Ambient

variable {G : Type*} [Group G] [Finite G]

/-- Ambient version: `H ≤ C_G(t)`, conclusion about the index of `H` in `C_G(t)`. -/
theorem prime_dvd_relIndex {t y : G} {H : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hy : orderOf y = p) (hH : H ≤ Subgroup.centralizer {t}) (hyH : y ∈ H)
    (hC : Nat.card ↥(Subgroup.centralizer {y} ⊓ Subgroup.centralizer {t}) ≤
      Nat.card ↥(H ⊓ Subgroup.centralizer {y}))
    (hrat : ∀ k : ℤ, ¬ (p : ℤ) ∣ k → ∃ h ∈ H, h * y * h⁻¹ = y ^ k)
    (hfus : ∀ c ∈ Subgroup.centralizer {t}, c⁻¹ * y * c ∈ H →
      ∃ h ∈ H, ∃ k : ℤ, ¬ (p : ℤ) ∣ k ∧ h * (c⁻¹ * y * c) * h⁻¹ = y ^ k) :
    p ∣ H.relIndex (Subgroup.centralizer {t}) - 1 := by
  set Cc : Subgroup G := Subgroup.centralizer {t} with hCc
  have hyC : y ∈ Cc := hH hyH
  let y' : Cc := ⟨y, hyC⟩
  have hy' : orderOf y' = p := by rw [Subgroup.orderOf_mk]; exact hy
  have hy'H : y' ∈ H.subgroupOf Cc := hyH
  have hle : H ⊓ Subgroup.centralizer {y} ≤ Subgroup.centralizer {y} ⊓ Cc :=
    fun g hg => ⟨hg.2, hH hg.1⟩
  have heq := Subgroup.eq_of_le_of_card_ge hle hC
  have hcent : Subgroup.centralizer {y'} ≤ H.subgroupOf Cc := by
    intro g hg
    have h1 : (g : G) ∈ Subgroup.centralizer {y} := by
      rw [Subgroup.mem_centralizer_iff] at hg ⊢
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact congrArg Subtype.val (hg y' (Set.mem_singleton _))
    have : (g : G) ∈ H ⊓ Subgroup.centralizer {y} := by rw [heq]; exact ⟨h1, g.2⟩
    exact this.1
  refine prime_dvd_index_sub_one hp hy' hy'H ?_
  have hF := fixUniqueSub_zpowers (H := H.subgroupOf Cc) (y := y') hp hy' hcent ?_ ?_
  · exact hF
  · intro k hk
    obtain ⟨h, hh, he⟩ := hrat k hk
    exact ⟨⟨h, hH hh⟩, hh, Subtype.ext (by simpa using he)⟩
  · intro c hc
    obtain ⟨h, hh, k, hk, he⟩ := hfus c c.2 (by exact hc)
    exact ⟨⟨h, hH hh⟩, hh, k, hk, Subtype.ext (by simpa using he)⟩

end Ambient

end CFSG.LeanEval.Ore.M3B
