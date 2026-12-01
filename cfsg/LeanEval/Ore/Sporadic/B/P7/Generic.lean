module

public import LeanEval.Ore.Sporadic.B.P7.Decomp
public import LeanEval.Ore.Sporadic.Local.Cover
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# P7: `hodd_7` modulo the 7A-centraliser data

For `t` of order 7 with `|C(t)| ∣ 564480` and no elements of order 49 in `C(t)`: every
`g ∈ C(t)` with `t ∈ ⟨g⟩`, `3, 5 ∤ o(g)`, not of 7-power order and (if `o(g)` is even) with
non-2B involution power, is `C(t)`-conjugate to `t^a · reps j`, where `reps` are class
representatives of the nontrivial 2-elements of `C(t)`.  Witnesses are then needed only for the
`t^a · reps j` satisfying the same side conditions.
-/

public section

namespace CFSG.LeanEval.Ore.P7

open Subgroup

variable {G : Type*} [Group G]

/-- The side conditions of `HOdd'` at `p = 7`. -/
@[expose] def Hyp7 (t zB x : G) : Prop :=
  t ∈ zpowers x ∧ (∀ q : ℕ, q.Prime → q ≠ 2 → q < 7 → ¬ q ∣ orderOf x) ∧
    (¬ ∃ k : ℕ, orderOf x = 7 ^ k) ∧
    (orderOf x % 2 = 0 → ¬ IsConj (x ^ (orderOf x / 2)) zB)

theorem Hyp7.conj {t zB g : G} (c : G) (hct : c * t * c⁻¹ = t) (h : Hyp7 t zB g) :
    Hyp7 t zB (c * g * c⁻¹) := by
  have ho : orderOf (c * g * c⁻¹) = orderOf g := by
    have := MulEquiv.orderOf_eq (MulAut.conj c) g
    simpa [MulAut.conj_apply] using this
  have hp : ∀ m : ℕ, (c * g * c⁻¹) ^ m = c * g ^ m * c⁻¹ := fun m => by rw [conj_pow]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, by rw [ho]; exact h2, by rw [ho]; exact h3, fun he => ?_⟩
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h1
    refine mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← hct, ← hk, conj_zpow]
  · rw [ho] at he ⊢
    rw [hp]
    intro hc
    apply h4 he
    have : IsConj (c * g ^ (orderOf g / 2) * c⁻¹) (g ^ (orderOf g / 2)) :=
      (isConj_iff.mpr ⟨c⁻¹, by group⟩)
    exact this.symm.trans hc |>.symm.symm

variable [Finite G]

theorem hodd7_generic (t zB : G) (ht : orderOf t = 7)
    (hCdvd : Nat.card (centralizer ({t} : Set G)) ∣ 564480)
    (h49 : ∀ x ∈ centralizer ({t} : Set G), orderOf x ≠ 49) {ι : Type*} (reps : ι → G)
    (hcover : ∀ s ∈ centralizer ({t} : Set G), (∃ k : ℕ, orderOf s = 2 ^ k) → s ≠ 1 →
      ∃ (j : ι) (c : G), c ∈ centralizer ({t} : Set G) ∧ c * s * c⁻¹ = reps j)
    (hwit : ∀ (j : ι) (a : ℕ), Hyp7 t zB (t ^ a * reps j) → t ^ a * reps j ∈ commutatorSet G) :
    ∀ g ∈ centralizer ({t} : Set G), Hyp7 t zB g → g ∈ commutatorSet G := by
  intro g hgC hH
  obtain ⟨htg, hq, hnp, h2B⟩ := hH
  set N := orderOf g with hN
  have hNdvd : N ∣ 564480 := (Subgroup.orderOf_dvd_natCard _ hgC).trans hCdvd
  have h3 : ¬ 3 ∣ N := hq 3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : ¬ 5 ∣ N := hq 5 (by norm_num) (by norm_num) (by norm_num)
  have hcop : Nat.Coprime N 45 := by
    have h3' : Nat.Coprime N 3 := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3))
    have h5' : Nat.Coprime N 5 := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5))
    have : Nat.Coprime N (3 ^ 2 * 5) := Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 h3') h5'
    simpa using this
  have hN2 : N ∣ 2 ^ 8 * 7 ^ 2 := by
    have : N ∣ (2 ^ 8 * 7 ^ 2) * 45 := by norm_num at hNdvd ⊢; exact hNdvd
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.mp hN2
  obtain ⟨e, he8, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  obtain ⟨f, hf2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hz
  have h7dvd : 7 ∣ N := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp htg
    have htN : t ^ N = 1 := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hN,
        pow_orderOf_eq_one, one_zpow]
    rw [← ht]; exact orderOf_dvd_of_pow_eq_one htN
  rw [← hyz] at h7dvd hN
  have hf1 : f = 1 := by
    rcases Nat.lt_or_ge f 1 with hf0 | hf0
    · have : f = 0 := by omega
      subst this
      have : 7 ∣ 2 ^ e := by simpa using h7dvd
      have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)
      omega
    · by_contra hne
      have hf2' : f = 2 := by omega
      subst hf2'
      have h2e : 2 ^ e ≠ 0 := by positivity
      have hord : orderOf (g ^ (2 ^ e)) = 49 := by
        rw [orderOf_pow_of_dvd h2e (by rw [← hN]; exact Dvd.intro _ rfl), ← hN]
        exact Nat.mul_div_cancel_left 49 (by positivity)
      exact h49 _ (pow_mem hgC _) hord
  subst hf1
  have he1 : 1 ≤ e := by
    by_contra h0
    have : e = 0 := by omega
    subst this
    exact hnp ⟨1, by simpa using hN.symm⟩
  obtain ⟨a, s, hsg, hs1, hs2, hga⟩ := decomp_two_seven t g ht htg he1 (by simpa using hN.symm)
  have hsC : s ∈ centralizer ({t} : Set G) := by
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hsg
    exact zpow_mem hgC m
  obtain ⟨j, c, hc, hcs⟩ := hcover s hsC hs2 hs1
  have hct : c * t * c⁻¹ = t := by
    have := (mem_centralizer_iff.mp hc) t rfl
    rw [mul_inv_eq_iff_eq_mul]; exact this.symm
  have hHg : Hyp7 t zB g := ⟨htg, hq, hnp, h2B⟩
  have hconj : c * g * c⁻¹ = t ^ a * reps j := by
    rw [hga, show c * (t ^ a * s) * c⁻¹ = (c * t * c⁻¹) ^ a * (c * s * c⁻¹) by
      rw [conj_pow]; group, hct, hcs]
  have hmem := hwit j a (hconj ▸ hHg.conj c hct)
  exact mem_commutatorSet_of_conj c (hconj ▸ hmem)

end CFSG.LeanEval.Ore.P7
