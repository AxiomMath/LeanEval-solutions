module

public import Mathlib

/-!
# Centraliser orders through a quotient by a central subgroup of exponent `2`

If `φ : K →* B` is onto with kernel consisting of central elements of order dividing `2`
(as for `πB : C_M(t) → B`, whose kernel is `⟨t⟩`), then for `z` of order `5` and a lift `ẑ` with
`ẑ^5 = 1`, the centraliser of `z` is the image of the centraliser of `ẑ`, so `|C_B(z)|` divides
`|C_M(ẑ)|`.  Generic in the prime `p`.
-/

public section

namespace CFSG.LeanEval.Ore.FiveLift

open Subgroup

variable {M B : Type*} [Group M] [Group B]

/-- The centraliser of `z` in `B` lies in the image of the centraliser of a lift `zh` (kernel central of exponent 2, `zh ^ 5 = 1`). -/
theorem centralizer_le_map (K : Subgroup M) (φ : K →* B) (hs : Function.Surjective φ)
    (hker : ∀ k : K, φ k = 1 → (∀ c : K, c * k = k * c) ∧ k ^ 2 = 1)
    {z : B} {zh : K} (hzh : φ zh = z) (h5 : zh ^ 5 = 1) :
    centralizer ({z} : Set B) ≤ (centralizer ({zh} : Set K)).map φ := by
  intro b hb
  obtain ⟨bh, rfl⟩ := hs b
  refine ⟨bh, ?_, rfl⟩
  show bh ∈ centralizer ({zh} : Set K)
  rw [mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  have hb' : z * φ bh = φ bh * z := mem_centralizer_iff.1 hb z rfl
  set k : K := bh * zh * bh⁻¹ * zh⁻¹ with hkdef
  have hk1 : φ k = 1 := by
    rw [hkdef]; simp only [map_mul, map_inv, hzh]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]; exact hb'.symm
  obtain ⟨hc, hk2⟩ := hker k hk1
  have hy : bh * zh * bh⁻¹ = k * zh := by rw [hkdef]; group
  have hy5 : (bh * zh * bh⁻¹) ^ 5 = 1 := by rw [conj_pow, h5]; simp
  rw [hy, Commute.mul_pow (hc zh).symm] at hy5
  have hk5 : k ^ 5 = k := by
    rw [show 5 = 2 * 2 + 1 by norm_num, pow_succ, pow_mul, hk2]; simp
  rw [hk5, h5, mul_one] at hy5
  rw [hy5] at hkdef
  have : bh * zh * bh⁻¹ = zh := by
    have := hy; rw [hy5, one_mul] at this; exact this
  calc zh * bh = (bh * zh * bh⁻¹) * bh := by rw [this]
    _ = bh * zh := by group

/-- An element `z` of `B` with `z ^ 5 = 1` has a lift `zh` with `zh ^ 5 = 1`. -/
theorem exists_lift (K : Subgroup M) (φ : K →* B) (hs : Function.Surjective φ)
    (hker : ∀ k : K, φ k = 1 → (∀ c : K, c * k = k * c) ∧ k ^ 2 = 1)
    {z : B} (hz : z ^ 5 = 1) : ∃ zh : K, φ zh = z ∧ zh ^ 5 = 1 := by
  obtain ⟨y, rfl⟩ := hs z
  have h1 : φ (y ^ 5) = 1 := by rw [map_pow]; exact hz
  have h2 := (hker _ h1).2
  refine ⟨y ^ 6, ?_, ?_⟩
  · rw [map_pow, show 6 = 5 + 1 by norm_num, pow_succ, hz, one_mul]
  · rw [← pow_mul, show 6 * 5 = 5 * 2 * 3 by norm_num, pow_mul, pow_mul, h2]; simp

/-- A lift `zh` with `zh ^ 5 = 1` of an element of order 5 has order 5 in `M`. -/
theorem orderOf_lift {K : Subgroup M} {zh : K} {z : B} (φ : K →* B) (hzh : φ zh = z)
    (h5 : zh ^ 5 = 1) (hz : orderOf z = 5) : orderOf (zh : M) = 5 := by
  have h1 : orderOf zh = 5 := by
    refine ((Nat.dvd_prime (by norm_num)).1 (orderOf_dvd_of_pow_eq_one h5)).resolve_left ?_
    intro h
    rw [orderOf_eq_one_iff] at h
    rw [h, map_one] at hzh
    rw [← hzh, orderOf_one] at hz
    omega
  rw [Subgroup.orderOf_coe]; exact h1

/-- `|C_K(zh)|` divides `|C_M(zh)|` for `K ≤ M`. -/
theorem card_centralizer_dvd_aux (K : Subgroup M) (zh : K) :
    Nat.card (centralizer ({zh} : Set K)) ∣ Nat.card (centralizer ({(zh : M)} : Set M)) := by
  have hle : (centralizer ({zh} : Set K)).map K.subtype ≤ centralizer ({(zh : M)} : Set M) := by
    rintro _ ⟨c, hc, rfl⟩
    have hc' := mem_centralizer_iff.1 hc
    show (c : M) ∈ centralizer ({(zh : M)} : Set M)
    rw [mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    exact congrArg Subtype.val (hc' zh rfl)
  rw [← Subgroup.card_map_of_injective K.subtype_injective]
  exact Subgroup.card_dvd_of_le hle

/-- The image of a subgroup under `φ` has order dividing the subgroup order. -/
theorem dvd_step1 (K : Subgroup M) (φ : K →* B) (zh : K) :
    Nat.card ((centralizer ({zh} : Set K)).map φ) ∣ Nat.card (centralizer ({zh} : Set K)) :=
  Subgroup.card_map_dvd (f := φ) (H := centralizer ({zh} : Set K))

/-- `|C_B(z)|` divides the order of the image of `C_K(zh)`. -/
theorem dvd_step2 (K : Subgroup M) (φ : K →* B) (hs : Function.Surjective φ)
    (hker : ∀ k : K, φ k = 1 → (∀ c : K, c * k = k * c) ∧ k ^ 2 = 1) {z : B} {zh : K}
    (hzh : φ zh = z) (h5 : zh ^ 5 = 1) :
    Nat.card (centralizer ({z} : Set B)) ∣ Nat.card ((centralizer ({zh} : Set K)).map φ) :=
  Subgroup.card_dvd_of_le (centralizer_le_map K φ hs hker hzh h5)

/-- For `z` of order 5 there is a lift `zh` of order 5 with `|C_B(z)| ∣ |C_M(zh)|`. -/
theorem card_dvd_of_lift (K : Subgroup M) (φ : K →* B) (hs : Function.Surjective φ)
    (hker : ∀ k : K, φ k = 1 → (∀ c : K, c * k = k * c) ∧ k ^ 2 = 1)
    {z : B} (hz : orderOf z = 5) :
    ∃ zh : K, orderOf (zh : M) = 5 ∧
      Nat.card (centralizer ({z} : Set B)) ∣ Nat.card (centralizer ({(zh : M)} : Set M)) := by
  have hz5 : z ^ 5 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  obtain ⟨zh, hzh, h5⟩ := exists_lift K φ hs hker hz5
  exact ⟨zh, orderOf_lift φ hzh h5 hz,
    (dvd_step2 K φ hs hker hzh h5).trans ((dvd_step1 K φ zh).trans (card_centralizer_dvd_aux K zh))⟩

/-- generic prime: if `p` divides no centraliser order `a, b` in `M` of an element of order `5`
(each such centraliser has order `a` or `b`), then `p ∤ |C_B(z)|` for all `z` of order `5`. -/
theorem not_dvd_of_M (K : Subgroup M) (φ : K →* B) (hs : Function.Surjective φ)
    (hker : ∀ k : K, φ k = 1 → (∀ c : K, c * k = k * c) ∧ k ^ 2 = 1)
    (p a b : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (hM : ∀ x : M, orderOf x = 5 →
      Nat.card (centralizer ({x} : Set M)) = a ∨ Nat.card (centralizer ({x} : Set M)) = b)
    (z : B) (hz : orderOf z = 5) : ¬ p ∣ Nat.card (centralizer ({z} : Set B)) := by
  obtain ⟨zh, ho, hd⟩ := card_dvd_of_lift K φ hs hker hz
  intro hp
  have hp' := hp.trans hd
  rcases hM _ ho with h | h <;> rw [h] at hp'
  exacts [ha hp', hb hp']

end CFSG.LeanEval.Ore.FiveLift
