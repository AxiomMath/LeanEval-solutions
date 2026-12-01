module

public import LeanEval.Ore.Sporadic.Local.Sylow
public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.ZMod.Basic

/-!
# Generic lemmas for the B-P covering pieces

Conjugation by a normaliser element on powers of `t`, Sylow/prime-order criteria for membership in
`⟨t⟩`, and the fact that all powers of `t` are commutators when `a - 1` is prime to the order.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- If `x t x⁻¹ = t ^ a` then `x ^ j t x⁻¹ ^ j = t ^ (a ^ j)`. -/
theorem conj_pow_pow_eq {t x : G} {a : ℕ} (hx : x * t * x⁻¹ = t ^ a) (j : ℕ) :
    x ^ j * t * (x ^ j)⁻¹ = t ^ (a ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x ^ (j + 1) * t * (x ^ (j + 1))⁻¹ = x * (x ^ j * t * (x ^ j)⁻¹) * x⁻¹ := by
      rw [pow_succ', mul_inv_rev]; group
    rw [e, ih, ← conj_pow, hx, ← pow_mul, pow_succ, mul_comm]

/-- Representatives of the order-`p` classes: if `t` is normalised by `x` acting as `a` and the
multiples `m ∈ M` cover `(ℤ/p)ˣ` modulo `⟨a⟩`, then every order-`p` element is conjugate to some
`t ^ m`. -/
theorem exists_conj_pow_mem [Finite G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {t x : G} (ht : orderOf t = p) {a : ℕ}
    (hx : x * t * x⁻¹ = t ^ a) (M : List ℕ)
    (hM : ∀ k, k < p → 0 < k → ∃ m ∈ M, ∃ j : ℕ, j < p ∧ (a ^ j * m) % p = k)
    {s : G} (hs : orderOf s = p) : ∃ m ∈ M, IsConj (t ^ m) s := by
  obtain ⟨y, k, hk0, hkp, hy⟩ := exists_conj_eq_pow hp hdvd hnd ht hs
  obtain ⟨m, hm, j, -, hj⟩ := hM k hkp hk0
  refine ⟨m, hm, ?_⟩
  have h1 : x ^ j * t ^ m * (x ^ j)⁻¹ = t ^ k := by
    rw [← conj_pow, conj_pow_pow_eq hx j, ← pow_mul, ← hj, pow_eq_pow_iff_modEq, ht]
    exact (Nat.mod_modEq _ _).symm
  refine isConj_iff.2 ⟨y⁻¹ * x ^ j, ?_⟩
  have h2 : y * s * y⁻¹ = t ^ k := hy
  calc y⁻¹ * x ^ j * t ^ m * (y⁻¹ * x ^ j)⁻¹ = y⁻¹ * (x ^ j * t ^ m * (x ^ j)⁻¹) * y := by group
    _ = s := by rw [h1, ← h2]; group

/-- If `p ∥ |G|` and every prime of `orderOf g` other than `p` is excluded, then
`t ∈ ⟨g⟩` of order `p` forces `g ∈ ⟨t⟩`. -/
theorem mem_zpowers_of_only_prime [Finite G] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {t g : G} (ht : orderOf t = p) (hg : t ∈ Subgroup.zpowers g)
    (hq : ∀ q : ℕ, q.Prime → q ∣ orderOf g → q = p) : g ∈ Subgroup.zpowers t := by
  have hpd : p ∣ orderOf g := ht ▸ orderOf_dvd_of_mem_zpowers hg
  have hgd : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
  obtain ⟨m, hm⟩ := hpd
  have hm1 : m = 1 := by
    by_contra h
    obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd h
    have hqo : q ∣ orderOf g := hm ▸ Dvd.dvd.mul_left hqm p
    have := hq q hqp hqo
    rw [this] at hqm
    exact hnd (by rw [pow_two]; exact (Nat.mul_dvd_mul_left p hqm).trans (hm ▸ hgd))
  rw [hm1, mul_one] at hm
  have hcard : Nat.card (Subgroup.zpowers t) = Nat.card (Subgroup.zpowers g) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, ht, hm]
  have hle : Subgroup.zpowers t ≤ Subgroup.zpowers g := by
    rw [Subgroup.zpowers_le]; exact hg
  have := Subgroup.eq_of_le_of_card_ge hle hcard.ge
  exact this ▸ Subgroup.mem_zpowers g

/-- Every power of `t` is a commutator when `t` is conjugate to `t ^ a` with `a - 1` prime to `p`. -/
theorem zpowers_subset_commutatorSet {p : ℕ} (hp : p.Prime) {t x : G} (ht : orderOf t = p) {a : ℕ}
    (hx : x * t * x⁻¹ = t ^ a) (ha : Nat.Coprime (a - 1) p) {g : G}
    (hg : g ∈ Subgroup.zpowers t) : g ∈ commutatorSet G := by
  have hdg : orderOf g ∣ p := ht ▸ orderOf_dvd_of_mem_zpowers (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers t) hg)
  have hfin : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdg hp.pos
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have hxg : x * t ^ i * x⁻¹ = (t ^ i) ^ (a : ℤ) := by
    rw [← conj_zpow, hx, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  refine mem_commutatorSet_of_conj_zpow x a hxg ?_ hfin
  have hd : orderOf (t ^ i) ∣ p := hdg
  have hap : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha; exact absurd ha hp.ne_one
    · exact h
  have hc : Nat.Coprime (a - 1) (orderOf (t ^ i)) := Nat.Coprime.coprime_dvd_right hd ha
  have : ((a : ℤ) - 1 : ℤ) = ((a - 1 : ℕ) : ℤ) := by omega
  rw [this, Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).2 hc

/-- If `x t x⁻¹ = t ^ a` then `x t⁻¹ x⁻¹ = (t⁻¹) ^ a`. -/
theorem conj_inv_pow {t x : G} {a : ℕ} (hx : x * t * x⁻¹ = t ^ a) :
    x * t⁻¹ * x⁻¹ = (t⁻¹) ^ a := by
  have := congrArg (·⁻¹) hx
  simpa [mul_assoc, inv_pow] using this

/-- `g ∈ ⟨t⟩` for `t` of order the top prime `p ∥ |G|`, no involution commuting with `t`,
and the odd primes `< p` excluded from `orderOf g`. -/
theorem mem_zpowers_of_top [Finite G] {p : ℕ} (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ Nat.card G)
    (htop : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p)
    {t g : G} (ht : orderOf t = p) (hno2 : ∀ z : G, orderOf z = 2 → z * t = t * z → False)
    (hgt : g * t = t * g) (hg : t ∈ Subgroup.zpowers g)
    (hodd : ∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) : g ∈ Subgroup.zpowers t := by
  refine mem_zpowers_of_only_prime hp hnd ht hg fun q hq hqd => ?_
  have hqB : q ∣ Nat.card G := hqd.trans (orderOf_dvd_natCard g)
  have hqp := htop q hq hqB
  by_cases h2 : q = 2
  · subst h2
    exfalso
    have hzo : orderOf (g ^ (orderOf g / 2)) = 2 := orderOf_pow_div_prime hq hqd (isOfFinOrder_of_finite g)
    have hzt : g ^ (orderOf g / 2) * t = t * g ^ (orderOf g / 2) :=
      (Commute.pow_left (show Commute g t from hgt) _).eq
    exact hno2 _ hzo hzt
  · by_contra hne
    exact hodd q hq h2 (lt_of_le_of_ne hqp hne) hqd

/-- Variant of `mem_zpowers_of_top` with primes above `p` excluded by hypothesis. -/
theorem mem_zpowers_of_primes [Finite G] {p : ℕ} (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ Nat.card G)
    {t g : G} (ht : orderOf t = p) (hno2 : ∀ z : G, orderOf z = 2 → z * t = t * z → False)
    (hgt : g * t = t * g) (hg : t ∈ Subgroup.zpowers g)
    (hodd : ∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g)
    (hbig : ∀ q, q.Prime → p < q → ¬ q ∣ orderOf g) : g ∈ Subgroup.zpowers t := by
  refine mem_zpowers_of_only_prime hp hnd ht hg fun q hq hqd => ?_
  by_cases h2 : q = 2
  · subst h2
    exfalso
    have hzo : orderOf (g ^ (orderOf g / 2)) = 2 := orderOf_pow_div_prime hq hqd (isOfFinOrder_of_finite g)
    have hzt : g ^ (orderOf g / 2) * t = t * g ^ (orderOf g / 2) :=
      (Commute.pow_left (show Commute g t from hgt) _).eq
    exact hno2 _ hzo hzt
  · rcases lt_trichotomy q p with h | h | h
    · exact (hodd q hq h2 h hqd).elim
    · exact h
    · exact (hbig q hq h hqd).elim

/-- If `u` commutes with `t` and `|C(u)| = c`, then `orderOf t ∣ c`. -/
theorem orderOf_dvd_of_commute_card [Finite G] {u t : G} {c : ℕ} (hc : u * t = t * u)
    (hC : Nat.card (Subgroup.centralizer ({u} : Set G)) = c) : orderOf t ∣ c := by
  have hm : t ∈ Subgroup.centralizer ({u} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.2 hc.symm
  have := Subgroup.orderOf_dvd_natCard _ hm
  rwa [hC] at this

/-- If a prime `q` divides `orderOf g` and `g` commutes with `t`, there is `u` of order `q` commuting with `t`. -/
theorem exists_prime_order_commute [Finite G] {g t : G} {q : ℕ} (hq : q.Prime) (hqd : q ∣ orderOf g)
    (hgt : g * t = t * g) : ∃ u : G, orderOf u = q ∧ u * t = t * u :=
  ⟨g ^ (orderOf g / q), orderOf_pow_div_prime hq hqd (isOfFinOrder_of_finite g),
    (Commute.pow_left (show Commute g t from hgt) _).eq⟩

end CFSG.LeanEval.Ore
