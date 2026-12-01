module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.NormLemma
public import LeanEval.Ore.Sporadic.Local.Sylow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Pair assembly for `{29, 41, 59, 71}`

Generic in a finite group `G`: from normaliser words (`HasNormWord`), "no involution commutes
with an element of order `q`" (`NoInvolCommute`) and `p² ∤ |G|`, no element has order divisible
by two distinct primes of `{29, 41, 59, 71}`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

/-- a normaliser word: `y` of order `p` and `g` with `g y g⁻¹ = y^k`, `k` of order `n` mod `p` -/
@[expose] def HasNormWord (G : Type*) [Group G] (p n : ℕ) : Prop :=
  ∃ (y g : G) (k : ℕ), orderOf y = p ∧ g * y * g⁻¹ = y ^ k ∧ orderOf (k : ZMod p) = n

/-- no involution commutes with an element of order `q` -/
@[expose] def NoInvolCommute (G : Type*) [Group G] (q : ℕ) : Prop :=
  ∀ t z : G, orderOf t = 2 → orderOf z = q → t * z ≠ z * t

/-- **Route lemma.**  If `g` has order divisible by `p` and `q`, `p` carries a word with `k` of
order `n`, and `v_r(q-1) < v_r(n)`, then some element of order `r` commutes with an element of
order `q`. -/
theorem route {G : Type*} [Group G] [Finite G] {p q n r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hw : HasNormWord G p n)
    (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r n) {g : G} (hpg : p ∣ orderOf g)
    (hqg : q ∣ orderOf g) : ∃ h z : G, orderOf h = r ∧ orderOf z = q ∧ Commute h z := by
  obtain ⟨y0, g0, k, hy0, hg0, hk⟩ := hw
  have hpd : p ∣ Nat.card G := hpg.trans (orderOf_dvd_natCard g)
  set yg := g ^ (orderOf g / p) with hyg
  set z := g ^ (orderOf g / q) with hz
  have hyo : orderOf yg = p := orderOf_pow_orderOf_div (orderOf_pos g).ne' hpg
  have hzo : orderOf z = q := orderOf_pow_orderOf_div (orderOf_pos g).ne' hqg
  obtain ⟨x, j, -, -, hx⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow hp hpd hpnd hy0 hyo
  -- hx : x * yg * x⁻¹ = y0 ^ j
  have hg' : (x⁻¹ * g0 * x) * yg * (x⁻¹ * g0 * x)⁻¹ = yg ^ k := by
    have h1 : yg = x⁻¹ * y0 ^ j * x := by rw [← hx]; group
    have h2 : (x⁻¹ * g0 * x) * yg * (x⁻¹ * g0 * x)⁻¹ = x⁻¹ * (g0 * y0 ^ j * g0⁻¹) * x := by
      rw [h1]; group
    have h3 : yg ^ k = x⁻¹ * (y0 ^ j) ^ k * x := by
      have := conj_pow (a := x⁻¹) (b := y0 ^ j) (i := k)
      rw [h1]; simpa using this
    have h4 : g0 * y0 ^ j * g0⁻¹ = (y0 ^ j) ^ k := by
      rw [← conj_pow, hg0, ← pow_mul, ← pow_mul, mul_comm]
    rw [h2, h3, h4]
  set Q := Subgroup.zpowers z with hQ
  have hQc : Nat.card Q = q := by rw [Nat.card_zpowers, hzo]
  have hQC : ∀ x ∈ Q, Commute x yg := by
    intro x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have : Commute z yg := by
      rw [hz, hyg]; exact (Commute.refl g).pow_pow _ _
    exact this.zpow_left i
  haveI : Fact q.Prime := ⟨hq⟩
  have hkr : padicValNat r (q - 1) < padicValNat r (orderOf (k : ZMod p)) := by rw [hk]; exact hv
  obtain ⟨h, hh, hC⟩ := exists_orderOf_eq_prime_centralizer hq hyo hQc hqnd hQC hg' hr hkr
  refine ⟨h, z, hh, hzo, ?_⟩
  exact (Subgroup.mem_centralizer_iff.1 hC z (Subgroup.mem_zpowers z)).symm


section Core

variable {G : Type*} [Group G] [Finite G]

private theorem pair_two {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hw : HasNormWord G p n)
    (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat 2 (q - 1) < padicValNat 2 n) (hf : NoInvolCommute G q) {g : G}
    (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) : False := by
  obtain ⟨h, z, hh, hz, hc⟩ := route hp hq Nat.prime_two hw hpnd hqnd hv hpg hqg
  exact hf h z hh hz hc.eq

/-- no element has order divisible by `29` and `71` -/
theorem not_29_71 (n29 : ¬ 29 ^ 2 ∣ Nat.card G) (n71 : ¬ 71 ^ 2 ∣ Nat.card G)
    (w29 : HasNormWord G 29 4) (f71 : NoInvolCommute G 71) {g : G}
    (h29 : 29 ∣ orderOf g) (h71 : 71 ∣ orderOf g) : False :=
  pair_two (by norm_num) (by norm_num) w29 n29 n71 (by decide +kernel) f71 h29 h71

/-- **Pair assembly** for `{29, 41, 59, 71}`. -/
theorem bigpair_core (n29 : ¬ 29 ^ 2 ∣ Nat.card G) (n41 : ¬ 41 ^ 2 ∣ Nat.card G)
    (n59 : ¬ 59 ^ 2 ∣ Nat.card G) (n71 : ¬ 71 ^ 2 ∣ Nat.card G)
    (w41 : HasNormWord G 41 8) (w29 : HasNormWord G 29 4) (w59 : HasNormWord G 59 29)
    (f29 : NoInvolCommute G 29) (f59 : NoInvolCommute G 59) (f71 : NoInvolCommute G 71)
    (g : G) : ∀ p ∈ ({29, 41, 59, 71} : Finset ℕ), ∀ q ∈ ({29, 41, 59, 71} : Finset ℕ),
      p ∣ orderOf g → q ∣ orderOf g → p = q := by
  have p4129 : 41 ∣ orderOf g → 29 ∣ orderOf g → False := fun a b =>
    pair_two (by norm_num) (by norm_num) w41 n41 n29 (by decide +kernel) f29 a b
  have p4159 : 41 ∣ orderOf g → 59 ∣ orderOf g → False := fun a b =>
    pair_two (by norm_num) (by norm_num) w41 n41 n59 (by decide +kernel) f59 a b
  have p4171 : 41 ∣ orderOf g → 71 ∣ orderOf g → False := fun a b =>
    pair_two (by norm_num) (by norm_num) w41 n41 n71 (by decide +kernel) f71 a b
  have p2971 : 29 ∣ orderOf g → 71 ∣ orderOf g → False := fun a b =>
    not_29_71 n29 n71 w29 f71 a b
  have p2959 : 29 ∣ orderOf g → 59 ∣ orderOf g → False := fun a b =>
    pair_two (by norm_num) (by norm_num) w29 n29 n59 (by decide +kernel) f59 a b
  have p5971 : 59 ∣ orderOf g → 71 ∣ orderOf g → False := fun a b => by
    have := a
    obtain ⟨h, z, hh, hz, hc⟩ := route (by norm_num) (by norm_num) (by norm_num : (29 : ℕ).Prime)
      w59 n59 n71 (by decide +kernel) a b
    have hm : orderOf (h * z) = 29 * 71 := by
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hh, hz]; norm_num), hh, hz]
    exact not_29_71 n29 n71 w29 f71 (g := h * z) (by rw [hm]; exact Dvd.intro _ rfl)
      (by rw [hm]; exact Dvd.intro_left _ rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) hp hq <;>
    first | rfl | (exfalso; simp_all)

end Core


theorem hasNormWord_of {G : Type*} [Group G] {p k n : ℕ}
    (h : ∃ y g : G, orderOf y = p ∧ g * y * g⁻¹ = y ^ k) (hn : orderOf (k : ZMod p) = n) :
    HasNormWord G p n := by
  obtain ⟨y, g, hy, hg⟩ := h
  exact ⟨y, g, k, hy, hg, hn⟩

theorem orderOf_three_41 : orderOf ((3 : ℕ) : ZMod 41) = 8 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

theorem orderOf_twelve_29 : orderOf ((12 : ℕ) : ZMod 29) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

theorem orderOf_three_59 : orderOf ((3 : ℕ) : ZMod 59) = 29 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

/-- from the three `ny*` word statements -/
theorem words_of_ny {G : Type*} [Group G]
    (n41 : ∃ y g : G, orderOf y = 41 ∧ g * y * g⁻¹ = y ^ 3)
    (n29 : ∃ y g : G, orderOf y = 29 ∧ g * y * g⁻¹ = y ^ 12)
    (n59 : ∃ y g : G, orderOf y = 59 ∧ g * y * g⁻¹ = y ^ 3) :
    HasNormWord G 41 8 ∧ HasNormWord G 29 4 ∧ HasNormWord G 59 29 :=
  ⟨hasNormWord_of n41 orderOf_three_41, hasNormWord_of n29 orderOf_twelve_29,
    hasNormWord_of n59 orderOf_three_59⟩

end CFSG.LeanEval.Ore.M.BigPair
