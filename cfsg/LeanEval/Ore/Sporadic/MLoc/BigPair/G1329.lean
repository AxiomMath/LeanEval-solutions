module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.P1329
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases

/-!
# (13,29): no element of order 13 commutes with an element of order 29

Block theorem `no_13_29` for any finite group `M` of Monster order, with the unfinished Monster
facts as hypotheses:
* `hD` : `|C(u) ∩ C(y)| ≤ 87` for an explicit `u` of order 3 commuting with `y` (3A route:
  `u ~ zetaM`, `coverHom : C(zetaM) → Fi24'` with kernel `<zetaM>`, `card_cent_of_order29`);
* `hexcl` : every prime dividing the order of an element of `C(y)` is `3`, `13` or `29`
  (F2(29), F5(29), F7(29), F11(29), and the pair results for 17, 19, 23, 31, 41, 47, 59, 71).
Then `|C(y)| = 3 · 13^i · 29` with `i ≥ 1` (if a 13-element commutes with `y`), `|N(P):C(P)| ∣ 28`,
and `|M| / (|C(y)| e) ≡ 1 (mod 29)` fails for all such `i`, `e`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

/-- the arithmetic: no `i ∈ {1,2,3}`, `e ∣ 28`, `c ≡ 1 (mod 29)` with `3·13^i·29·e·c = |M|` -/
theorem monster_count_1329 {i e c : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (he : e ∣ 28)
    (hc : c % 29 = 1)
    (h : 3 * 13 ^ i * 29 * e * c =
      2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 *
        59 * 71) : False := by
  have he28 : e ≤ 28 := Nat.le_of_dvd (by norm_num) he
  interval_cases i <;> interval_cases e <;> norm_num at he <;> omega

variable {M : Type*} [Group M] [Finite M]

theorem centralizer_zpowers_eq (y : M) :
    centralizer (zpowers y : Set M) = centralizer {y} := by
  ext g
  rw [mem_centralizer_iff, mem_centralizer_singleton_iff]
  constructor
  · intro h; exact (h y (mem_zpowers y)).symm
  · rintro h _ ⟨i, rfl⟩
    exact (Commute.zpow_left (show Commute y g from h.symm) i).eq

theorem no_13_29
    (hM : Nat.card M = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 *
      31 * 41 * 47 * 59 * 71)
    {y : M} (hy : orderOf y = 29)
    {u : M} (hu : orderOf u = 3) (huy : u * y = y * u)
    (hD : Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) ≤ 87)
    (hexcl : ∀ w : M, w * y = y * w → ∀ r : ℕ, r.Prime → r ∣ orderOf w →
      r = 3 ∨ r = 13 ∨ r = 29)
    {z : M} (hz : orderOf z = 13) (hzy : z * y = y * z) : False := by
  haveI h29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  set C : Subgroup M := centralizer {y}
  -- the Sylow 29-subgroup `<y>`
  have hyp : IsPGroup 29 (zpowers y) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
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
      have h2 : 29 ^ 2 ∣ Nat.card M := (pow_dvd_pow 29 (show 2 ≤ m by omega)).trans hdvd
      rw [hM] at h2; norm_num at h2
    interval_cases m
    all_goals norm_num
  have hCP : centralizer ((P : Subgroup M) : Set M) = C := by
    rw [hPeq]; exact centralizer_zpowers_eq y
  -- `|N(P) : C(P)| ∣ 28`
  set N := normalizer ((P : Subgroup M) : Set M)
  have hCN : C ≤ N := hCP ▸ Subgroup.centralizer_le_normalizer _
  have he : C.relIndex N ∣ 28 := by
    have key := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (P : Subgroup M).normalizerMonoidHom)
    rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hCP] at key
    have hPc : Nat.card (P : Subgroup M) = 29 := by rw [hPeq, Nat.card_zpowers, hy]
    haveI : IsCyclic (P : Subgroup M) := isCyclic_of_prime_card hPc
    rwa [IsCyclic.card_mulAut, hPc, Nat.totient_prime h29.out] at key
  -- `|M| = |C| · e · n₂₉`
  have hcount : Nat.card M = Nat.card C * C.relIndex N * Nat.card (Sylow 29 M) := by
    have hidx : N.index = Nat.card (Sylow 29 M) := (Sylow.card_eq_index_normalizer P).symm
    rw [mul_assoc, ← hidx, Subgroup.relIndex_mul_index hCN, Subgroup.card_mul_index C]
  have hsyl : Nat.card (Sylow 29 M) % 29 = 1 := card_sylow_modEq_one 29 M
  -- the shape of `|C|`
  have hprime : ∀ r : ℕ, r.Prime → r ∣ Nat.card C → r = 3 ∨ r = 13 ∨ r = 29 := by
    intro r hr hrC
    haveI : Fact r.Prime := ⟨hr⟩
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := C) r hrC
    have hwy : (w : M) * y = y * w := mem_centralizer_singleton_iff.mp w.2
    exact hexcl _ hwy r hr (by rw [Subgroup.orderOf_coe, hw])
  have hCM : Nat.card C ∣ 3 ^ 20 * 13 ^ 3 * 29 *
      (2 ^ 46 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 17 * 19 * 23 * 31 * 41 * 47 * 59 * 71) := by
    have := Subgroup.card_subgroup_dvd_card C
    rw [hM] at this
    convert this using 1
  have hcop : Nat.Coprime (Nat.card C)
      (2 ^ 46 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 17 * 19 * 23 * 31 * 41 * 47 * 59 * 71) := by
    apply Nat.coprime_of_dvd
    intro k hk hkC hkR
    rcases hprime k hk hkC with rfl | rfl | rfl
    all_goals revert hkR; norm_num
  have hCS : Nat.card C ∣ 3 ^ 20 * 13 ^ 3 * 29 := hcop.dvd_of_dvd_mul_right hCM
  have hmem : ∀ w : M, w * y = y * w → w ∈ C := fun w hw => mem_centralizer_singleton_iff.mpr hw
  have h3 : 3 ∣ Nat.card C := hu ▸ Subgroup.orderOf_dvd_natCard C (hmem u huy)
  have h13 : 13 ∣ Nat.card C := hz ▸ Subgroup.orderOf_dvd_natCard C (hmem z hzy)
  have h29C : 29 ∣ Nat.card C :=
    hy ▸ Subgroup.orderOf_dvd_natCard C (hmem y rfl)
  have h9 := not_nine_dvd_card_centralizer hy hu huy hD
  obtain ⟨m, hm⟩ := h3
  have hm3 : ¬ 3 ∣ m := fun h => h9 (by rw [hm]; exact Nat.mul_dvd_mul_left 3 h)
  have hmS : m ∣ 13 ^ 3 * 29 := by
    have h1 : m ∣ 3 ^ 19 * (13 ^ 3 * 29) := by
      have : 3 * m ∣ 3 * (3 ^ 19 * (13 ^ 3 * 29)) := by
        rw [← hm]; convert hCS using 1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
    have hc : Nat.Coprime m (3 ^ 19) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3).symm
    exact hc.dvd_of_dvd_mul_left h1
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hmS
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp ha
  rcases (Nat.dvd_prime (by norm_num)).mp hb with rfl | rfl
  · -- `b = 1`: then `29 ∤ |C|`
    rw [hm] at h29C
    interval_cases i <;> norm_num at h29C
  · have hi1 : 1 ≤ i := by
      by_contra h0
      rw [hm, show i = 0 by omega] at h13
      norm_num at h13
    refine monster_count_1329 hi1 hi he hsyl ?_
    rw [← hM, hcount, hm]; ring

end CFSG.LeanEval.Ore.M.BigPair
