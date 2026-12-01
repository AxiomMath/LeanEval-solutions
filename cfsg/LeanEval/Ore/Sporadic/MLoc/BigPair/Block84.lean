module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block13_17

/-!
# (13,17): the block theorem with the lower bound `84 ∣ |C(y)|`

Variant of `no_13_17_block` (Block13_17.lean) which replaces the hypothesis `169 ∤ |C(y)|` by
`84 ∣ |C(y)|` (`C(17A) = 17 × L₃(2)` contains elements of order `3`, `4` and `7`).
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

/-- the arithmetic: no `i ≤ 3`, `j,k ≤ 1`, `l ≤ 3`, `c ≡ 1 (mod 17)` with
`84 ∣ 2^i·3^j·7^k·13^l·17`, `13 ∣ 2^i·3^j·7^k·13^l·17` and `2^i·3^j·7^k·13^l·17·16·c = |M|` -/
theorem monster_count_84 {i j k l c : ℕ} (hi : i ≤ 3) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 3)
    (h84 : 84 ∣ 2 ^ i * 3 ^ j * 7 ^ k * 13 ^ l * 17)
    (h13 : 13 ∣ 2 ^ i * 3 ^ j * 7 ^ k * 13 ^ l * 17) (hc : c % 17 = 1)
    (h : 2 ^ i * 3 ^ j * 7 ^ k * 13 ^ l * 17 * 16 * c =
      2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 *
        59 * 71) : False := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> omega

/-- the `17`-part: `v ∣ 17` and `17 ∣ 2^i·3^j·7^k·13^l·v` force `v = 17` -/
theorem exp_84 {i j k l v : ℕ} (hi : i ≤ 3) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 3)
    (hv : v ∣ 17) (h17 : 17 ∣ 2 ^ i * 3 ^ j * 7 ^ k * 13 ^ l * v) : v = 17 := by
  rcases (Nat.dvd_prime (by norm_num)).mp hv with rfl | rfl
  · exfalso
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> omega
  · rfl

section Block

open Subgroup

variable {M : Type*} [Group M] [Finite M]

/-- **Block theorem for `(13,17)`, variant with a lower bound**: in a group of Monster order with
a normaliser word for `17` (`g y g⁻¹ = y^k`, `k` of order `16` mod `17`), if the centraliser of `y`
has only the primes `2,3,7,13,17`, `2`-, `3`-, `7`-parts at most `8, 3, 7`, and order divisible
by `84 = 2² · 3 · 7`, then `13 ∤ |C(y)|` (the Sylow-`17` count `|M| = |C(y)| · 16 · n₁₇`,
`n₁₇ ≡ 1 mod 17`, has no solution with `13 ∣ |C(y)|`). -/
theorem no_13_17_block_84
    (hM : Nat.card M = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 *
      31 * 41 * 47 * 59 * 71)
    {y : M} (hy : orderOf y = 17) {g : M} {k : ℕ} (hgk : g * y * g⁻¹ = y ^ k)
    (hk : 16 ∣ orderOf (k : ZMod 17))
    (hexcl : ∀ w : M, w * y = y * w → ∀ r : ℕ, r.Prime → r ∣ orderOf w →
      r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 17)
    (h2 : ¬ 16 ∣ Nat.card (centralizer {y} : Subgroup M))
    (h3 : ¬ 9 ∣ Nat.card (centralizer {y} : Subgroup M))
    (h7 : ¬ 49 ∣ Nat.card (centralizer {y} : Subgroup M))
    (h84 : 84 ∣ Nat.card (centralizer {y} : Subgroup M))
    (h13C : 13 ∣ Nat.card (centralizer {y} : Subgroup M)) : False := by
  haveI h17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  set C : Subgroup M := centralizer {y}
  have hyp : IsPGroup 17 (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  obtain ⟨P, hP⟩ := hyp.exists_le_sylow
  have hPeq : (P : Subgroup M) = zpowers y := by
    symm
    apply Subgroup.eq_of_le_of_card_ge hP
    obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
    have hdvd : Nat.card (P : Subgroup M) ∣ Nat.card M := Subgroup.card_subgroup_dvd_card _
    rw [hm] at hdvd ⊢
    rw [Nat.card_zpowers, hy]
    have : m ≤ 1 := by
      by_contra hc
      have h2 : 17 ^ 2 ∣ Nat.card M := (pow_dvd_pow 17 (show 2 ≤ m by omega)).trans hdvd
      rw [hM] at h2; norm_num at h2
    interval_cases m
    all_goals norm_num
  have hCP : centralizer ((P : Subgroup M) : Set M) = C := by
    rw [hPeq]; exact centralizer_zpowers_eq y
  set N := normalizer ((P : Subgroup M) : Set M)
  have hCN : C ≤ N := hCP ▸ Subgroup.centralizer_le_normalizer _
  have hPc : Nat.card (P : Subgroup M) = 17 := by rw [hPeq, Nat.card_zpowers, hy]
  haveI : IsCyclic (P : Subgroup M) := isCyclic_of_prime_card hPc
  have hker : (P : Subgroup M).normalizerMonoidHom.ker = C.subgroupOf N := by
    rw [Subgroup.normalizerMonoidHom_ker, hCP]
  have hidxN : Nat.card (N ⧸ (P : Subgroup M).normalizerMonoidHom.ker) = C.relIndex N := by
    rw [hker]; rfl
  have he : C.relIndex N ∣ 16 := by
    have key := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (P : Subgroup M).normalizerMonoidHom)
    rw [hidxN, IsCyclic.card_mulAut, hPc, Nat.totient_prime h17.out] at key
    exact key
  -- `16 ∣ e`: the element `g` has order `16` modulo `C`
  have hconj : ∀ x : M, x ∈ zpowers y → g * x * g⁻¹ ∈ zpowers y := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
    refine mem_zpowers_iff.mpr ⟨k * i, ?_⟩
    rw [← conj_zpow, hgk, ← zpow_natCast, ← zpow_mul]
  have hgN : g ∈ N := by
    have hle : (zpowers y).map (MulAut.conj g).toMonoidHom ≤ zpowers y := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hconj x hx
    have heq : (zpowers y).map (MulAut.conj g).toMonoidHom = zpowers y := by
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hPeq]
    refine ⟨hconj x, fun hx => ?_⟩
    have : g * x * g⁻¹ ∈ (zpowers y).map (MulAut.conj g).toMonoidHom := by rw [heq]; exact hx
    obtain ⟨x', hx', hx'e⟩ := this
    have : x' = x := by simpa using hx'e
    exact this ▸ hx'
  set ng : N := ⟨g, hgN⟩
  set qg := (QuotientGroup.mk ng : N ⧸ (P : Subgroup M).normalizerMonoidHom.ker)
  have hq : ∀ j : ℕ, qg ^ j = 1 → 16 ∣ j := by
    intro j hj
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hker, Subgroup.mem_subgroupOf,
      mem_centralizer_singleton_iff] at hj
    have h1 : (g ^ j) * y = y * (g ^ j) := by simpa using hj
    have h2 := conj_pow_pow hgk j
    have h3 : y ^ (k ^ j) = y := by
      rw [← h2, h1]; group
    have h4 : (k ^ j : ℕ) % 17 = 1 % 17 := by
      have := (pow_eq_pow_iff_modEq (x := y) (n := k ^ j) (m := 1)).mp (by rw [h3, pow_one])
      rw [hy] at this
      exact this
    have h5 : ((k : ZMod 17)) ^ j = 1 := by
      have : (((k ^ j : ℕ)) : ZMod 17) = ((1 : ℕ) : ZMod 17) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h4
      simpa using this
    exact hk.trans (orderOf_dvd_of_pow_eq_one h5)
  have h16e : 16 ∣ C.relIndex N := by
    rw [← hidxN]
    exact (hq _ (pow_orderOf_eq_one qg)).trans (orderOf_dvd_natCard qg)
  have he16 : C.relIndex N = 16 := Nat.dvd_antisymm he h16e
  have hcount : Nat.card M = Nat.card C * C.relIndex N * Nat.card (Sylow 17 M) := by
    have hidx : N.index = Nat.card (Sylow 17 M) := (Sylow.card_eq_index_normalizer P).symm
    rw [mul_assoc, ← hidx, Subgroup.relIndex_mul_index hCN, Subgroup.card_mul_index C]
  have hsyl : Nat.card (Sylow 17 M) % 17 = 1 := card_sylow_modEq_one 17 M
  have hprime : ∀ r : ℕ, r.Prime → r ∣ Nat.card C → r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 17 := by
    intro r hr hrC
    haveI : Fact r.Prime := ⟨hr⟩
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := C) r hrC
    have hwy : (w : M) * y = y * w := mem_centralizer_singleton_iff.mp w.2
    exact hexcl _ hwy r hr (by rw [Subgroup.orderOf_coe, hw])
  have hCM : Nat.card C ∣ (2 ^ 46 * 3 ^ 20 * 7 ^ 6 * 13 ^ 3 * 17) *
      (5 ^ 9 * 11 ^ 2 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71) := by
    have := Subgroup.card_subgroup_dvd_card C
    rw [hM] at this
    convert this using 1
  have hcop : Nat.Coprime (Nat.card C) (5 ^ 9 * 11 ^ 2 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71) := by
    apply Nat.coprime_of_dvd
    intro k hk hkC hkR
    rcases hprime k hk hkC with rfl | rfl | rfl | rfl | rfl
    all_goals revert hkR; norm_num
  have hCS := hcop.dvd_of_dvd_mul_right hCM
  have hyC : y ∈ C := mem_centralizer_singleton_iff.mpr rfl
  have h17C : 17 ∣ Nat.card C := hy ▸ Subgroup.orderOf_dvd_natCard C hyC
  obtain ⟨u1, v1, hu1, hv1, e1⟩ := Nat.dvd_mul.mp hCS
  obtain ⟨u2, v2, hu2, hv2, e2⟩ := Nat.dvd_mul.mp hu1
  obtain ⟨u3, v3, hu3, hv3, e3⟩ := Nat.dvd_mul.mp hu2
  obtain ⟨u4, v4, hu4, hv4, e4⟩ := Nat.dvd_mul.mp hu3
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu4
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hv4
  obtain ⟨k', hk', rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hv3
  obtain ⟨l, hl, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hv2
  have hcC : Nat.card C = 2 ^ i * 3 ^ j * 7 ^ k' * 13 ^ l * v1 := by
    rw [← e1, ← e2, ← e3, ← e4]
  have d2 : 2 ^ i ∣ Nat.card C := ⟨3 ^ j * 7 ^ k' * 13 ^ l * v1, by rw [hcC]; ring⟩
  have d3 : 3 ^ j ∣ Nat.card C := ⟨2 ^ i * 7 ^ k' * 13 ^ l * v1, by rw [hcC]; ring⟩
  have d7 : 7 ^ k' ∣ Nat.card C := ⟨2 ^ i * 3 ^ j * 13 ^ l * v1, by rw [hcC]; ring⟩
  have hi3 : i ≤ 3 := by
    by_contra hc
    exact h2 (((by norm_num : 16 ∣ 2 ^ 4).trans (pow_dvd_pow 2 (show 4 ≤ i by omega) ) ).trans d2)
  have hj1 : j ≤ 1 := by
    by_contra hc
    exact h3 (((by norm_num : 9 ∣ 3 ^ 2).trans (pow_dvd_pow 3 (show 2 ≤ j by omega) ) ).trans d3)
  have hk1 : k' ≤ 1 := by
    by_contra hc
    exact h7 (((by norm_num : 49 ∣ 7 ^ 2).trans (pow_dvd_pow 7 (show 2 ≤ k' by omega) ) ).trans d7)
  have h17' : 17 ∣ 2 ^ i * 3 ^ j * 7 ^ k' * 13 ^ l * v1 := hcC ▸ h17C
  have hv : v1 = 17 := exp_84 hi3 hj1 hk1 hl hv1 h17'
  subst hv
  refine monster_count_84 hi3 hj1 hk1 hl (hcC ▸ h84) (hcC ▸ h13C) hsyl ?_
  rw [← hM, hcount, he16, hcC]

end Block

end CFSG.LeanEval.Ore.M.BigPair
