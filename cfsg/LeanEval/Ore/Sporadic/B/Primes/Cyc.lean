module

public import LeanEval.Ore.Sporadic.B.Primes.Generic

/-!
# The H-piece lemma: covering in `C(t) = ⟨t⟩ × ψ(K)`

`cyc_cover`: let `t` have prime order `p`, let `ψ : K →* G` be injective with `p ∤ |K|` and image
commuting with `t`, and suppose `|C(t)| ≤ p · |K|` (so `C(t) = ⟨t⟩ × ψ(K)`). Let `x` normalise `⟨t⟩`
(`x t x⁻¹ = t ^ a`) and commute with `ψ(K)`. Take a list `R` of pairs `(m, k)`, each with
`t ^ m · ψ k ∈ commutatorSet G`, which covers the admissible `(i, k)` up to `x`-powers and `K`-conjugacy
(`hfus`, decidable for a concrete `K`). Then `HOdd p {t, t⁻¹}` holds, in the expanded form of
`B47_cover`.

`adm` is any decidable predicate on `K` that holds for every `k` whose order is prime to the odd primes
`< p` (`hadm`); `adm := fun _ => True` is always allowed.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- The set of commutators is closed under conjugation. -/
theorem conj_mem_commutatorSet' {g c : G} (hc : c ∈ commutatorSet G) :
    g * c * g⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := hc
  exact ⟨g * a * g⁻¹, g * b * g⁻¹, by simp only [commutatorElement_def]; group⟩

variable {K : Type*} [Group K] [Finite K]

/-- The H-piece covering lemma in `C(t) = ⟨t⟩ × ψ(K)`; see the module docstring. -/
theorem cyc_cover [Finite G] [Fintype K] [DecidableEq K] {p a : ℕ} (hp : p.Prime) {t x : G}
    (ht : orderOf t = p) (hx : x * t * x⁻¹ = t ^ a) (ψ : K →* G) (hψ : Function.Injective ψ)
    (hpK : ¬ p ∣ Nat.card K) (htψ : ∀ k, ψ k * t = t * ψ k) (hxψ : ∀ k, x * ψ k = ψ k * x)
    (hcard : Nat.card (Subgroup.centralizer ({t} : Set G)) ≤ p * Nat.card K)
    (adm : K → Prop) [DecidablePred adm]
    (hadm : ∀ k : K, (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf k) → adm k)
    (R : List (ℕ × K)) (hR : ∀ r ∈ R, t ^ r.1 * ψ r.2 ∈ commutatorSet G)
    (hfus : ∀ i, i < p → 0 < i → ∀ k : K, adm k →
      ∃ r ∈ R, ∃ j, j < p ∧ ∃ τ : K, (a ^ j * r.1) % p = i ∧ τ * r.2 * τ⁻¹ = k) :
    ∀ t' ∈ ({t, t⁻¹} : Set G), ∀ g ∈ Subgroup.centralizer {t'}, t' ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → g ∈ commutatorSet G := by
  intro t' ht' g hgt hg hodd
  -- reduce `t'` to `t`
  have hct : g ∈ Subgroup.centralizer ({t} : Set G) ∧ t ∈ Subgroup.zpowers g := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
    rcases ht' with rfl | rfl
    · exact ⟨hgt, hg⟩
    · refine ⟨?_, by simpa using Subgroup.inv_mem _ hg⟩
      rw [Subgroup.mem_centralizer_singleton_iff] at hgt ⊢
      have hc : Commute g t⁻¹ := hgt
      simpa using hc.inv_right.eq
  obtain ⟨hgc, htg⟩ := hct
  -- `⟨t⟩ ∩ ψ(K) = 1`
  have key : ∀ y : G, y ∈ Subgroup.zpowers t → ∀ k, y = ψ k → y = 1 := by
    intro y hy k hyk
    have h1 : orderOf y ∣ p := by rw [← ht]; exact orderOf_dvd_of_mem_zpowers hy
    have h2 : orderOf y ∣ Nat.card K := hyk ▸ (orderOf_map_dvd ψ k).trans (orderOf_dvd_natCard k)
    rcases (Nat.dvd_prime hp).1 h1 with h3 | h3
    · exact orderOf_eq_one_iff.1 h3
    · exact absurd (h3 ▸ h2) hpK
  -- `C(t) = ⟨t⟩ × ψ(K)`
  let f : Fin p × K → Subgroup.centralizer ({t} : Set G) := fun ik =>
    ⟨t ^ (ik.1 : ℕ) * ψ ik.2, by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (((Commute.refl t).pow_left _).mul_left (htψ ik.2)).eq⟩
  have hf : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h0 : t ^ (i : ℕ) * ψ k = t ^ (i' : ℕ) * ψ k' := congrArg Subtype.val h
    have h0' : t ^ (i : ℕ) = t ^ (i' : ℕ) * ψ k' * (ψ k)⁻¹ := eq_mul_inv_of_mul_eq h0
    have e : (t ^ (i' : ℕ))⁻¹ * t ^ (i : ℕ) = ψ (k' * k⁻¹) := by
      rw [h0', map_mul, map_inv]; group
    have e1 := key _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _))
      (Subgroup.npow_mem_zpowers _ _)) _ e
    rw [inv_mul_eq_one] at e1
    have hii : (i : ℕ) = i' := by
      have := e1.symm
      rw [pow_eq_pow_iff_modEq, ht] at this
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at this
    rw [← e1] at h0
    exact Prod.ext (Fin.ext hii) (hψ (mul_left_cancel h0))
  have hbij := hf.bijective_of_nat_card_le (by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin]; exact hcard)
  obtain ⟨⟨i, k⟩, hik⟩ := hbij.2 ⟨g, hgc⟩
  have hg' : g = t ^ (i : ℕ) * ψ k := (congrArg Subtype.val hik).symm
  -- `p ∤ i`
  have hi0 : 0 < (i : ℕ) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hg'
      rw [hg'] at htg
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 htg
      have h1 := key t (Subgroup.mem_zpowers t) (k ^ n) (by rw [map_zpow, hn])
      have h2 : orderOf t = 1 := orderOf_eq_one_iff.2 h1
      rw [ht] at h2
      exact hp.ne_one h2
    · exact h
  -- `k` is admissible
  have hk : adm k := by
    refine hadm k fun q hq hq2 hqp hqk => hodd q hq hq2 hqp ?_
    have hcomm : Commute (t ^ (i : ℕ)) (ψ k) := (show Commute t (ψ k) from (htψ k).symm).pow_left _
    have h1 : orderOf (t ^ (i : ℕ)) ∣ p := (orderOf_pow_dvd _).trans ht.dvd
    have h2 : orderOf (ψ k) ∣ Nat.card K := (orderOf_map_dvd ψ k).trans (orderOf_dvd_natCard k)
    have hco : Nat.Coprime (orderOf (t ^ (i : ℕ))) (orderOf (ψ k)) :=
      Nat.Coprime.coprime_dvd_left h1
        (Nat.Coprime.coprime_dvd_right h2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpK))
    rw [hg', hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hco, orderOf_injective ψ hψ k]
    exact hqk.mul_left _
  -- fuse to a listed representative
  obtain ⟨r, hr, j, -, τ, hj, hτ⟩ := hfus i i.2 hi0 k hk
  have h1 : ψ τ * t ^ r.1 * (ψ τ)⁻¹ = t ^ r.1 := by
    rw [((show Commute t (ψ τ) from (htψ τ).symm).pow_left r.1).symm.eq]; group
  have h2 : x ^ j * ψ k * (x ^ j)⁻¹ = ψ k := by
    rw [((show Commute x (ψ k) from hxψ k).pow_left j).eq]; group
  have h3 : x ^ j * t ^ r.1 * (x ^ j)⁻¹ = t ^ (a ^ j * r.1) := by
    rw [← conj_pow, conj_pow_pow_eq hx j, ← pow_mul]
  have h4 : t ^ (a ^ j * r.1) = t ^ (i : ℕ) := by
    rw [pow_eq_pow_iff_modEq, ht]
    show (a ^ j * r.1) % p = (i : ℕ) % p
    rw [hj, Nat.mod_eq_of_lt i.2]
  have hc : (x ^ j * ψ τ) * (t ^ r.1 * ψ r.2) * (x ^ j * ψ τ)⁻¹ = g := by
    calc (x ^ j * ψ τ) * (t ^ r.1 * ψ r.2) * (x ^ j * ψ τ)⁻¹
        = x ^ j * ((ψ τ * t ^ r.1 * (ψ τ)⁻¹) * (ψ τ * ψ r.2 * (ψ τ)⁻¹)) * (x ^ j)⁻¹ := by group
      _ = x ^ j * (t ^ r.1 * ψ k) * (x ^ j)⁻¹ := by
          rw [h1, ← hτ, map_mul, map_mul, map_inv]
      _ = (x ^ j * t ^ r.1 * (x ^ j)⁻¹) * (x ^ j * ψ k * (x ^ j)⁻¹) := by group
      _ = g := by rw [h3, h2, h4, hg']
  rw [← hc]
  exact conj_mem_commutatorSet' (hR r hr)

end CFSG.LeanEval.Ore
