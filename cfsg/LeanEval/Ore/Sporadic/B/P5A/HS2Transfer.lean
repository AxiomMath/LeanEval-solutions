module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Transfer of an outer-coset class cover along a central extension (piece A′, generic)

`Φ : C →* R` surjective with kernel `⟨t⟩` (`t` central of order 5), `P ≤ R` of index 2,
`E ≤ C` mapping onto `P` with `E ∩ ⟨t⟩ = 1`.  A cover of `R \ P` (elements of order prime to 15)
by eight conjugacy classes lifts to a cover of `{g ∈ C | Φ g ∉ P, t ∈ ⟨g⟩, 3 ∤ o(g)}` by
`t ^ a * reps i`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open Subgroup

variable {C R : Type*} [Group C] [Group R]

/-- A lift of `r` of the same order, when `5 ∤ o(r)`. -/
theorem exists_lift_same_order [Finite C] (Φ : C →* R) (hΦ : Function.Surjective Φ) (t : C)
    (ht : orderOf t = 5) (hker : ∀ c, Φ c = 1 ↔ c ∈ zpowers t) {r : R} {m : ℕ}
    (hm : orderOf r = m) (h5 : ¬ 5 ∣ m) (hm1 : 1 < m) :
    ∃ l : C, Φ l = r ∧ orderOf l = m := by
  obtain ⟨l0, hl0⟩ := hΦ r
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (show Nat.Coprime 5 m from (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5) hm1
  have hpow5 : ∀ z ∈ zpowers t, z ^ 5 = 1 := by
    intro z hz
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one,
      one_zpow]
  have hlm : (l0 ^ m) ^ 5 = 1 := by
    apply hpow5
    rw [← hker, map_pow, hl0, ← hm, pow_orderOf_eq_one]
  have hmod : 5 * u ≡ 1 [MOD m] := by
    unfold Nat.ModEq; rw [hu, Nat.mod_eq_of_lt hm1]
  have hrl : r ^ (5 * u) = r := by
    have := (pow_eq_pow_iff_modEq (x := r) (n := 5 * u) (m := 1)).mpr (hm ▸ hmod)
    simpa using this
  have hΦl : Φ (l0 ^ (5 * u)) = r := by rw [map_pow, hl0, hrl]
  refine ⟨l0 ^ (5 * u), hΦl, ?_⟩
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    calc (l0 ^ (5 * u)) ^ m = ((l0 ^ m) ^ 5) ^ u := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = 1 := by rw [hlm, one_pow]
  · rw [← hm, ← hΦl]; exact orderOf_map_dvd Φ _

/-- Powering a lift by `e ≡ 1 (mod m)`, `5 ∣ e`, fixes its order at `m = o(Φ l)`. -/
theorem lift_pow_order [Finite C] (Φ : C →* R) (t : C) (ht : orderOf t = 5)
    (hker : ∀ c, Φ c = 1 ↔ c ∈ zpowers t) (l0 : C) {m : ℕ} (hm : orderOf (Φ l0) = m)
    {e : ℕ} (he1 : e ≡ 1 [MOD m]) (he5 : 5 ∣ e) :
    Φ (l0 ^ e) = Φ l0 ∧ orderOf (l0 ^ e) = m := by
  have hpow5 : ∀ z ∈ zpowers t, z ^ 5 = 1 := by
    intro z hz
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one,
      one_zpow]
  have hlm : (l0 ^ m) ^ 5 = 1 := by
    apply hpow5
    rw [← hker, map_pow, ← hm, pow_orderOf_eq_one]
  have hΦ : Φ (l0 ^ e) = Φ l0 := by
    rw [map_pow]
    have := (pow_eq_pow_iff_modEq (x := Φ l0) (n := e) (m := 1)).mpr (hm ▸ he1)
    simpa using this
  refine ⟨hΦ, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    obtain ⟨f, hf⟩ := he5
    calc (l0 ^ e) ^ m = ((l0 ^ m) ^ 5) ^ f := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, hf]; congr 1; ring
      _ = 1 := by rw [hlm, one_pow]
  · rw [← hm, ← hΦ]; exact orderOf_map_dvd Φ _

theorem not_five_dvd_orderOf_image [Finite C] [Finite R] (Φ : C →* R) (t : C) (ht : orderOf t = 5)
    (htc : ∀ c, t * c = c * t) (hker : ∀ c, Φ c = 1 ↔ c ∈ zpowers t) (P : Subgroup R)
    (hP2 : ∀ r : R, r ∉ P → r ^ 2 ∈ P) (E : Subgroup C) (hEP : ∀ x ∈ P, ∃ e ∈ E, Φ e = x)
    (hEt : ∀ e ∈ E, e ∈ zpowers t → e = 1) {g : C} (hg : t ∈ zpowers g) :
    ¬ 5 ∣ orderOf (Φ g) := by
  intro h5
  have hpow5 : ∀ z ∈ zpowers t, z ^ 5 = 1 := by
    intro z hz
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one,
      one_zpow]
  set nb := orderOf (Φ g) with hnb
  set N := orderOf g with hN
  have hnbpos : 0 < nb := orderOf_pos _
  have hdvd : nb ∣ N := orderOf_map_dvd Φ g
  have hgnb : g ^ nb ∈ zpowers t := by
    rw [← hker, map_pow, hnb, pow_orderOf_eq_one]
  have hN5 : N ∣ 5 * nb := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul]; exact hpow5 _ hgnb
  have hNne : N ≠ nb := by
    intro hNnb
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hg
    have h1 : Φ t = 1 := (hker t).mpr (mem_zpowers t)
    rw [← hk, map_zpow] at h1
    have h2 : (nb : ℤ) ∣ k := (orderOf_dvd_iff_zpow_eq_one).mpr h1
    obtain ⟨q, hq⟩ := h2
    have h3 : g ^ nb = 1 := by rw [← hNnb]; exact pow_orderOf_eq_one g
    have : t = 1 := by
      rw [← hk, hq, zpow_mul, zpow_natCast, h3, one_zpow]
    rw [this, orderOf_one] at ht; omega
  have hN5' : N = 5 * nb := by
    obtain ⟨c, hc⟩ := hdvd
    have hc5 : c ∣ 5 := by
      have : nb * c ∣ nb * 5 := by rw [← hc, mul_comm nb 5]; exact hN5
      exact Nat.dvd_of_mul_dvd_mul_left hnbpos this
    rcases (Nat.dvd_prime (by norm_num)).mp hc5 with rfl | rfl
    · exact absurd (by rw [hc, mul_one]) hNne
    · rw [hc]; ring
  obtain ⟨j, hj⟩ := h5
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp at hj; omega
    · exact h
  have hord5 : orderOf (Φ g ^ j) = 5 := by
    rw [orderOf_pow_of_dvd (by omega) ⟨5, by rw [← hnb, hj]; ring⟩, ← hnb, hj]
    exact Nat.mul_div_cancel 5 hjpos
  have hmemP : Φ g ^ j ∈ P := by
    by_cases hP : Φ g ^ j ∈ P
    · exact hP
    · have h2 := hP2 _ hP
      have hx5 : (Φ g ^ j) ^ 5 = 1 := by rw [← hord5]; exact pow_orderOf_eq_one _
      have h6 : (Φ g ^ j) = ((Φ g ^ j) ^ 2) ^ 3 := by
        generalize Φ g ^ j = x at hx5
        rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, hx5, one_mul]
      rw [h6]; exact P.pow_mem h2 3
  obtain ⟨e, he, hΦe⟩ := hEP _ hmemP
  have hker' : g ^ j * e⁻¹ ∈ zpowers t := by
    rw [← hker, map_mul, map_inv, map_pow, hΦe, mul_inv_cancel]
  obtain ⟨s, hs⟩ := mem_zpowers_iff.mp hker'
  have hge : g ^ j = t ^ s * e := by rw [hs]; group
  have hcomm : Commute (t ^ s) e := ((show Commute t e from htc e).zpow_left s)
  have h5e : (g ^ j) ^ 5 = e ^ 5 := by
    rw [hge, hcomm.mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht,
      pow_orderOf_eq_one, one_zpow, one_mul]
  have he5 : e ^ 5 = 1 := by
    apply hEt _ (E.pow_mem he 5)
    rw [← h5e, ← pow_mul, show j * 5 = nb by omega]
    exact hgnb
  have : g ^ nb = 1 := by
    rw [← show j * 5 = nb by omega, pow_mul, h5e, he5]
  have := orderOf_dvd_of_pow_eq_one this
  have : N ≤ nb := Nat.le_of_dvd hnbpos this
  omega

theorem hs2_cover_of_lifts [Finite C] [Finite R] (Φ : C →* R) (hΦ : Function.Surjective Φ)
    (t : C) (ht : orderOf t = 5) (htc : ∀ c, t * c = c * t)
    (hker : ∀ c, Φ c = 1 ↔ c ∈ zpowers t) (P : Subgroup R) (hP2 : ∀ r : R, r ∉ P → r ^ 2 ∈ P)
    (E : Subgroup C) (hEP : ∀ x ∈ P, ∃ e ∈ E, Φ e = x) (hEt : ∀ e ∈ E, e ∈ zpowers t → e = 1)
    (repR : Fin 8 → R) (reps : Fin 8 → C) (hreps1 : ∀ k, Φ (reps k) = repR k)
    (hcov : ∀ r : R, r ∉ P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
      ∃ (k : Fin 8) (c : R) (n : ℕ), c * r * c⁻¹ = repR k ^ n) :
    ∀ g : C, Φ g ∉ P → t ∈ zpowers g → ¬ 3 ∣ orderOf g →
      ∃ (i : Fin 8) (c : C) (a n : ℕ), c * g * c⁻¹ = t ^ a * reps i ^ n := by
  intro g hgP htg h3
  have hr3 : ¬ 3 ∣ orderOf (Φ g) := fun h => h3 (h.trans (orderOf_map_dvd Φ g))
  have hr5 := not_five_dvd_orderOf_image Φ t ht htc hker P hP2 E hEP hEt htg
  obtain ⟨k, cb, n, hc⟩ := hcov (Φ g) hgP hr3 hr5
  obtain ⟨c, rfl⟩ := hΦ cb
  have hz : (reps k ^ n)⁻¹ * (c * g * c⁻¹) ∈ zpowers t := by
    rw [← hker, map_mul, map_inv, map_pow, hreps1, map_mul, map_mul, map_inv, ← hc]
    group
  obtain ⟨a, ha⟩ := (mem_powers_iff_mem_zpowers).mpr hz
  refine ⟨k, c, a, n, ?_⟩
  have ha' : t ^ a = (reps k ^ n)⁻¹ * (c * g * c⁻¹) := ha
  have h1 : c * g * c⁻¹ = reps k ^ n * t ^ a := by
    rw [ha']; group
  rw [h1]
  exact ((show Commute t (reps k) from htc _).pow_pow a n).eq.symm



theorem hs2_transfer [Finite C] [Finite R] (Φ : C →* R) (hΦ : Function.Surjective Φ) (t : C)
    (ht : orderOf t = 5) (htc : ∀ c, t * c = c * t) (hker : ∀ c, Φ c = 1 ↔ c ∈ zpowers t)
    (P : Subgroup R) (hP2 : ∀ r : R, r ∉ P → r ^ 2 ∈ P) (E : Subgroup C)
    (hEP : ∀ x ∈ P, ∃ e ∈ E, Φ e = x) (hEt : ∀ e ∈ E, e ∈ zpowers t → e = 1)
    (repR : Fin 8 → R) (hrepP : ∀ k, repR k ∉ P)
    (hrepo : ∀ k, orderOf (repR k) = ![2, 2, 4, 4, 4, 8, 8, 14] k)
    (hcov : ∀ r : R, r ∉ P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
      ∃ (k : Fin 8) (c : R) (n : ℕ), c * r * c⁻¹ = repR k ^ n) :
    ∃ reps : Fin 8 → C, (∀ i, Φ (reps i) ∉ P) ∧
      (∀ i, orderOf (reps i) = ![2, 2, 4, 4, 4, 8, 8, 14] i) ∧
      ∀ g : C, Φ g ∉ P → t ∈ zpowers g → ¬ 3 ∣ orderOf g →
        ∃ (i : Fin 8) (c : C) (a n : ℕ), c * g * c⁻¹ = t ^ a * reps i ^ n := by
  have hl : ∀ k : Fin 8, ∃ l : C, Φ l = repR k ∧ orderOf l = ![2, 2, 4, 4, 4, 8, 8, 14] k := by
    intro k
    refine exists_lift_same_order Φ hΦ t ht hker (hrepo k) ?_ ?_ <;> fin_cases k <;> simp
  choose reps hreps1 hreps2 using hl
  refine ⟨reps, fun i => by rw [hreps1]; exact hrepP i, hreps2, ?_⟩
  exact hs2_cover_of_lifts Φ hΦ t ht htc hker P hP2 E hEP hEt repR reps hreps1 hcov

end CFSG.LeanEval.Ore.P5A
