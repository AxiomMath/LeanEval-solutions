module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Ly, stage 5B: abstract reduction

Let `y` have order `5` with `|C(y)| = 3750 = 2·3·5⁴`, no element of order `25` in `C(y)`, and `k0 ∈ C(y)`
of order `3`.  If `y^i k0^e` (`1 ≤ i ≤ 4`, `0 ≤ e ≤ 2`) are commutators, then every odd-order `g ∈ C(y)` with
`y ∈ ⟨g⟩` and no prime `> 5` dividing its order is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.LeanEval.Ore

open scoped Pointwise

theorem sylow_three_conj {J : Type*} [Group J] [Finite J] (H : Subgroup J)
    (hH : Nat.card H = 3750) (a b : J) (ha : a ∈ H) (hb : b ∈ H) (hao : orderOf a = 3)
    (hbo : orderOf b = 3) : ∃ c ∈ H, ∃ j : ℤ, b = c * a ^ j * c⁻¹ := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a' : H := ⟨a, ha⟩
  let b' : H := ⟨b, hb⟩
  have ha'o : orderOf a' = 3 := by rw [← Subgroup.orderOf_coe]; exact hao
  have hb'o : orderOf b' = 3 := by rw [← Subgroup.orderOf_coe]; exact hbo
  have hcardP : ∀ x : H, orderOf x = 3 → Nat.card (Subgroup.zpowers x) = 3 := fun x hx => by
    rw [Nat.card_zpowers, hx]
  have hS : ∀ x : H, orderOf x = 3 → ∃ S : Sylow 3 H, (S : Subgroup H) = Subgroup.zpowers x := by
    intro x hx
    have hP : IsPGroup 3 (Subgroup.zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [hcardP x hx]; norm_num)
    have hidx : ¬ 3 ∣ (Subgroup.zpowers x).index := by
      have h1 := Subgroup.card_mul_index (Subgroup.zpowers x)
      rw [hcardP x hx, hH] at h1
      have : (Subgroup.zpowers x).index = 1250 := by omega
      rw [this]; norm_num
    exact ⟨hP.toSylow hidx, rfl⟩
  obtain ⟨S1, hS1⟩ := hS a' ha'o
  obtain ⟨S2, hS2⟩ := hS b' hb'o
  obtain ⟨c, hc⟩ : ∃ c : H, c • S1 = S2 := MulAction.exists_smul_eq H S1 S2
  have hmemQ : b' ∈ (S2 : Subgroup H) := by rw [hS2]; exact Subgroup.mem_zpowers b'
  have e := congrArg (fun S : Sylow 3 H => (S : Subgroup H)) hc
  rw [Sylow.smul_def] at hc
  have e : (S2 : Subgroup H) = (MulAut.conj c : MulAut H) • (S1 : Subgroup H) := by
    rw [← hc]; rfl
  have hm2 : b' ∈ (MulAut.conj c : MulAut H) • (S1 : Subgroup H) := by rw [← e]; exact hmemQ
  have hS1' : (S1 : Subgroup H) = Subgroup.zpowers a' := hS1
  rw [hS1', Subgroup.mem_smul_pointwise_iff_exists b' (MulAut.conj c : MulAut H) (Subgroup.zpowers a')] at hm2
  have hmem := hm2
  obtain ⟨x, hx, hxb⟩ := hmem
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  refine ⟨c.1, c.2, j, ?_⟩
  have := congrArg Subtype.val hxb
  simp only [MulAut.smul_def, MulAut.conj_apply] at this
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
  exact this.symm


theorem five_pow_form {J : Type*} [Group J] [Finite J] (y g : J) (hy : orderOf y = 5)
    (hg : orderOf g = 5) (hyg : y ∈ Subgroup.zpowers g) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ g = y ^ i := by
  have hle : Subgroup.zpowers y ≤ Subgroup.zpowers g := Subgroup.zpowers_le.2 hyg
  have heq : Subgroup.zpowers y = Subgroup.zpowers g := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, hy, hg]
  have hgm : g ∈ Subgroup.zpowers y := by rw [heq]; exact Subgroup.mem_zpowers g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hgm
  have hk' : y ^ (k % (5 : ℤ)) = g := by
    have := zpow_mod_orderOf y k
    rw [hy] at this
    rw [← hk]; simpa using this
  have hr0 : 0 ≤ k % (5 : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hr5 : k % (5 : ℤ) < 5 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨(k % (5 : ℤ)).toNat, ?_, ?_, ?_⟩
  · by_contra h0
    have : (k % (5 : ℤ)).toNat = 0 := by omega
    have h1 : k % (5 : ℤ) = 0 := by omega
    rw [h1, zpow_zero] at hk'
    rw [← hk', orderOf_one] at hg
    omega
  · omega
  · rw [← zpow_natCast, Int.toNat_of_nonneg hr0, hk']

theorem stage_five_of_witnesses {J : Type*} [Group J] [Finite J] (y k0 : J) (hy : orderOf y = 5)
    (hcard : Nat.card (Subgroup.centralizer ({y} : Set J)) = 3750)
    (hno25 : ∀ h ∈ Subgroup.centralizer ({y} : Set J), orderOf h ≠ 25)
    (hk0 : k0 ∈ Subgroup.centralizer ({y} : Set J)) (hk0o : orderOf k0 = 3)
    (hw : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ e : ℕ, e ≤ 2 → y ^ i * k0 ^ e ∈ commutatorSet J) :
    ∀ g ∈ Subgroup.centralizer ({y} : Set J), y ∈ Subgroup.zpowers g → Odd (orderOf g) →
      (∀ q, q.Prime → 5 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro g hg hyg hodd _
  have hgo : orderOf g ∣ 3750 := by
    have := orderOf_dvd_natCard (⟨g, hg⟩ : Subgroup.centralizer ({y} : Set J))
    rw [← Subgroup.orderOf_coe, hcard] at this
    exact this
  have hnodd : ¬ 2 ∣ orderOf g := by
    have := Nat.odd_iff.1 hodd; omega
  have h1875 : orderOf g ∣ 1875 := by
    have hcop : Nat.Coprime (orderOf g) 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnodd)
    exact hcop.dvd_of_dvd_mul_right (by simpa using hgo)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hyg
  have hyn : y ^ orderOf g = 1 := by
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  have h5n : 5 ∣ orderOf g := by
    have := orderOf_dvd_of_pow_eq_one hyn
    rwa [hy] at this
  have h25n : ¬ 25 ∣ orderOf g := by
    intro h25
    have hk : orderOf g / 25 ≠ 0 := by
      have := Nat.pos_of_dvd_of_pos h25 (orderOf_pos g)
      have := Nat.div_pos (Nat.le_of_dvd (orderOf_pos g) h25) (by norm_num)
      omega
    have hd : orderOf g / 25 ∣ orderOf g := Nat.div_dvd_of_dvd h25
    have ho := orderOf_pow_of_dvd hk hd
    have hmem : g ^ (orderOf g / 25) ∈ Subgroup.centralizer ({y} : Set J) :=
      Subgroup.pow_mem _ hg _
    apply hno25 _ hmem
    rw [ho]
    exact Nat.div_div_self h25 (orderOf_pos g).ne'
  have hdiv : orderOf g = 5 ∨ orderOf g = 15 := by
    have hmem : orderOf g ∈ Nat.divisors 1875 := Nat.mem_divisors.2 ⟨h1875, by norm_num⟩
    have hd : Nat.divisors 1875 = {1, 3, 5, 15, 25, 75, 125, 375, 625, 1875} := by decide +kernel
    rw [hd] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] at h5n h25n ⊢ <;> omega
  rcases hdiv with h5 | h15
  · obtain ⟨i, hi1, hi4, hgi⟩ := five_pow_form y g hy h5 hyg
    have := hw i hi1 hi4 0 (by norm_num)
    rw [pow_zero, mul_one] at this
    rw [hgi]; exact this
  · have hg15 : g ^ 15 = 1 := by rw [← h15]; exact pow_orderOf_eq_one g
    have h6 : orderOf (g ^ 6) = 5 := by
      rw [orderOf_pow' _ (by norm_num), h15]; norm_num
    have h10 : orderOf (g ^ 10) = 3 := by
      rw [orderOf_pow' _ (by norm_num), h15]; norm_num
    have hm5 : g ^ (m * 5) = 1 := by
      have : (g ^ m) ^ 5 = 1 := by rw [hm]; exact (hy ▸ pow_orderOf_eq_one y)
      rw [← zpow_natCast, ← zpow_mul] at this
      simpa using this
    have hdvd : (15 : ℤ) ∣ m * 5 := by
      have := orderOf_dvd_iff_zpow_eq_one.2 hm5
      rwa [h15] at this
    have h3m : (3 : ℤ) ∣ m := by omega
    obtain ⟨m', hm'⟩ := h3m
    have hyg6 : y ∈ Subgroup.zpowers (g ^ 6) := by
      refine Subgroup.mem_zpowers_iff.2 ⟨3 * m', ?_⟩
      rw [← hm, hm', ← zpow_natCast, ← zpow_mul]
      have e : ((6 : ℕ) : ℤ) * (3 * m') = 3 * m' + 15 * m' := by ring
      rw [e, zpow_add]
      have : g ^ (15 * m') = 1 := by
        rw [show (15 * m' : ℤ) = ((15 : ℕ) : ℤ) * m' by norm_num, zpow_mul, zpow_natCast, hg15,
          one_zpow]
      rw [this, mul_one]
    obtain ⟨i, hi1, hi4, hgi⟩ := five_pow_form y (g ^ 6) hy h6 hyg6
    have hg10 : g ^ 10 ∈ Subgroup.centralizer ({y} : Set J) := Subgroup.pow_mem _ hg _
    obtain ⟨c, hcH, j, hj⟩ := sylow_three_conj (Subgroup.centralizer ({y} : Set J)) hcard k0 (g ^ 10)
      hk0 hg10 hk0o h10
    have hk0j : k0 ^ j = k0 ^ ((j % 3).toNat) := by
      have h0 : 0 ≤ j % 3 := Int.emod_nonneg _ (by norm_num)
      have h := zpow_mod_orderOf k0 j
      rw [hk0o] at h
      simp only [Nat.cast_ofNat] at h
      rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      exact h.symm
    have hg16 : g = g ^ 6 * g ^ 10 := by
      rw [← pow_add]
      calc g = g ^ 15 * g := by rw [hg15, one_mul]
        _ = g ^ 16 := by rw [← pow_succ]
    have hcy : c * y = y * c := by
      exact Subgroup.mem_centralizer_singleton_iff.1 hcH
    have hcyi : c * y ^ i = y ^ i * c := Commute.pow_right (show Commute c y from hcy) i
    have hwit := hw i hi1 hi4 ((j % 3).toNat) (by omega)
    have hg' : g = c * (y ^ i * k0 ^ ((j % 3).toNat)) * c⁻¹ := by
      rw [hg16, hgi, hj, hk0j]
      calc y ^ i * (c * k0 ^ ((j % 3).toNat) * c⁻¹)
          = (y ^ i * c) * k0 ^ ((j % 3).toNat) * c⁻¹ := by group
        _ = (c * y ^ i) * k0 ^ ((j % 3).toNat) * c⁻¹ := by rw [hcyi]
        _ = _ := by group
    rw [hg']
    exact conj_mem_commutatorSet hwit c


end CFSG.LeanEval.Ore.LyR3
