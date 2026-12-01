module

public import LeanEval.Ore.Sporadic.LyR3.Five.Reduce

/-!
# Ly, stage 5A: abstract reduction

Sylow conjugacy into an explicit Sylow subgroup, and the case analysis on the order of `g ∈ C(x)`.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.LeanEval.Ore
open scoped Pointwise

/-- every `p`-element of `H` is `H`-conjugate into the Sylow `p`-subgroup `P` of `H` -/
theorem sylow_conj_mem {J : Type*} [Group J] [Finite J] {p m : ℕ} [Fact p.Prime] {k : ℕ}
    (H P : Subgroup J) (hPH : P ≤ H) (hHcard : Nat.card H = p ^ k * m) (hPcard : Nat.card P = p ^ k)
    (hm : ¬ p ∣ m) (s : J) (hsH : s ∈ H) {e : ℕ} (hs : orderOf s = p ^ e) :
    ∃ c ∈ H, c * s * c⁻¹ ∈ P := by
  have hPp : IsPGroup p P := IsPGroup.of_card hPcard
  have hP' : IsPGroup p (P.subgroupOf H) :=
    hPp.of_injective (Subgroup.subgroupOfEquivOfLe hPH).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hPH).injective
  have hcardP' : Nat.card (P.subgroupOf H) = p ^ k :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans hPcard
  have hidx : ¬ p ∣ (P.subgroupOf H).index := by
    have h1 := Subgroup.card_mul_index (P.subgroupOf H)
    rw [hcardP', hHcard] at h1
    have : (P.subgroupOf H).index = m := by
      have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    rw [this]; exact hm
  let S0 : Sylow p H := hP'.toSylow hidx
  let s' : H := ⟨s, hsH⟩
  have hs'o : orderOf s' = p ^ e := by rw [← Subgroup.orderOf_coe]; exact hs
  have hz : IsPGroup p (Subgroup.zpowers s') :=
    IsPGroup.of_card (n := e) (by rw [Nat.card_zpowers, hs'o])
  obtain ⟨S, hS⟩ := hz.exists_le_sylow
  obtain ⟨c, hc⟩ : ∃ c : H, c • S0 = S := MulAction.exists_smul_eq H S0 S
  have hmem : s' ∈ (S : Subgroup H) := hS (Subgroup.mem_zpowers s')
  rw [Sylow.smul_def] at hc
  have e1 : (S : Subgroup H) = (MulAut.conj c : MulAut H) • (S0 : Subgroup H) := by
    rw [← hc]; rfl
  rw [e1, Subgroup.mem_smul_pointwise_iff_exists s' (MulAut.conj c : MulAut H) (S0 : Subgroup H)] at hmem
  obtain ⟨u, hu, hus⟩ := hmem
  refine ⟨c⁻¹.1, c⁻¹.2, ?_⟩
  have h1 := congrArg Subtype.val hus
  simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h1
  have hu' : (u : J) ∈ P := hu
  have : (c⁻¹ : H).1 * s * (c⁻¹ : H).1⁻¹ = u := by
    have h2 : (c : J) * u * (c : J)⁻¹ = s := h1
    rw [← h2]; simp [mul_assoc]
  rw [this]; exact hu'

theorem mem_closure_pair {J : Type*} [Group J] (p1 p2 : J) (h12 : p1 * p2 = p2 * p1)
    (h1 : p1 ^ 3 = 1) (h2 : p2 ^ 3 = 1) {z : J} (hz : z ∈ Subgroup.closure ({p1, p2} : Set J)) :
    ∃ a b : ℕ, a < 3 ∧ b < 3 ∧ z = p1 ^ a * p2 ^ b := by
  have hc : Commute p1 p2 := h12
  induction hz using Subgroup.closure_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact ⟨1, 0, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by simp⟩
  | one => exact ⟨0, 0, by norm_num, by norm_num, by simp⟩
  | mul u v _ _ hu hv =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    obtain ⟨a', b', ha', hb', rfl⟩ := hv
    have e : p1 ^ a * p2 ^ b * (p1 ^ a' * p2 ^ b') = p1 ^ (a + a') * p2 ^ (b + b') := by
      rw [pow_add, pow_add]
      have := (hc.pow_pow a' b).eq
      calc p1 ^ a * p2 ^ b * (p1 ^ a' * p2 ^ b') = p1 ^ a * (p2 ^ b * p1 ^ a') * p2 ^ b' := by group
        _ = p1 ^ a * (p1 ^ a' * p2 ^ b) * p2 ^ b' := by rw [← this]
        _ = _ := by group
    have r1 : p1 ^ (a + a') = p1 ^ ((a + a') % 3) := by
      conv_lhs => rw [← Nat.mod_add_div (a + a') 3, pow_add, pow_mul, h1, one_pow, mul_one]
    have r2 : p2 ^ (b + b') = p2 ^ ((b + b') % 3) := by
      conv_lhs => rw [← Nat.mod_add_div (b + b') 3, pow_add, pow_mul, h2, one_pow, mul_one]
    exact ⟨(a + a') % 3, (b + b') % 3, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
      by rw [e, r1, r2]⟩
  | inv u _ hu =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    refine ⟨(3 - a) % 3, (3 - b) % 3, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), ?_⟩
    have hp1 : p1 ^ (3 - a) = (p1 ^ a)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel ha.le, h1]
    have hp2 : p2 ^ (3 - b) = (p2 ^ b)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hb.le, h2]
    have r1 : p1 ^ (3 - a) = p1 ^ ((3 - a) % 3) := by
      conv_lhs => rw [← Nat.mod_add_div (3 - a) 3, pow_add, pow_mul, h1, one_pow, mul_one]
    have r2 : p2 ^ (3 - b) = p2 ^ ((3 - b) % 3) := by
      conv_lhs => rw [← Nat.mod_add_div (3 - b) 3, pow_add, pow_mul, h2, one_pow, mul_one]
    rw [← r1, ← r2, hp1, hp2, mul_inv_rev]
    exact ((hc.pow_pow a b).inv_inv).eq.symm

theorem order_pow_div {J : Type*} [Group J] (g : J) {d : ℕ} (hd : d ∣ orderOf g) (hpos : 0 < orderOf g) :
    orderOf (g ^ (orderOf g / d)) = d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  have hk : orderOf g / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd) hd0).ne'
  rw [orderOf_pow_of_dvd hk (Nat.div_dvd_of_dvd hd)]
  exact Nat.div_div_self hd hpos.ne'

theorem card_closure_pair9 {J : Type*} [Group J] (p1 p2 : J) (h12 : p1 * p2 = p2 * p1)
    (h1 : p1 ^ 3 = 1) (h2 : p2 ^ 3 = 1)
    (hne : ∀ a b c d : Fin 3, (a, b) ≠ (c, d) → p1 ^ a.val * p2 ^ b.val ≠ p1 ^ c.val * p2 ^ d.val) :
    Nat.card (Subgroup.closure ({p1, p2} : Set J)) = 9 := by
  classical
  have hp1 : p1 ∈ Subgroup.closure ({p1, p2} : Set J) := Subgroup.subset_closure (Set.mem_insert _ _)
  have hp2 : p2 ∈ Subgroup.closure ({p1, p2} : Set J) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hinj : Function.Injective (fun u : Fin 3 × Fin 3 => p1 ^ u.1.val * p2 ^ u.2.val) := by
    intro u v h
    by_contra hne'
    exact hne u.1 u.2 v.1 v.2 hne' h
  let T : Finset J := Finset.univ.image (fun u : Fin 3 × Fin 3 => p1 ^ u.1.val * p2 ^ u.2.val)
  have hT : T.card = 9 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hS : ((Subgroup.closure ({p1, p2} : Set J) : Subgroup J) : Set J) = (T : Set J) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_closure_pair p1 p2 h12 h1 h2 hz
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_univ _, rfl⟩)
    · intro hz
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hp1 _) (Subgroup.pow_mem _ hp2 _)
  have : Nat.card (Subgroup.closure ({p1, p2} : Set J)) = Nat.card (T : Set J) := by
    rw [← SetLike.coe_sort_coe, hS]
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, hT]

theorem order_cases (n : ℕ) (h : n ∣ 140625) (h5 : 5 ∣ n) (h9 : ¬ 9 ∣ n) (h125 : ¬ 125 ∣ n)
    (hm : ¬ (3 ∣ n ∧ 25 ∣ n)) : n = 5 ∨ n = 25 ∨ n = 15 := by
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.1 (show n ∣ 3 ^ 2 * 5 ^ 6 by norm_num; exact h)
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd1
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 hd2
  interval_cases i <;> interval_cases j <;> omega

theorem stage_five_A_of_data {J : Type*} [Group J] [Finite J] (x p1 p2 : J) (hx : orderOf x = 5)
    (hcard : Nat.card (Subgroup.centralizer ({x} : Set J)) = 2250000)
    (hp1 : p1 ∈ Subgroup.centralizer ({x} : Set J)) (hp2 : p2 ∈ Subgroup.centralizer ({x} : Set J))
    (hp1o : p1 ^ 3 = 1) (hp2o : p2 ^ 3 = 1) (h12 : p1 * p2 = p2 * p1)
    (hP : Nat.card (Subgroup.closure ({p1, p2} : Set J)) = 9)
    (h125 : ∀ g ∈ Subgroup.centralizer ({x} : Set J), ¬ 125 ∣ orderOf g)
    (hmix : ∀ g ∈ Subgroup.centralizer ({x} : Set J), 3 ∣ orderOf g → 25 ∣ orderOf g → False)
    (hA25 : ∀ g ∈ Subgroup.centralizer ({x} : Set J), orderOf g = 25 → x ∈ Subgroup.zpowers g →
      g ∈ commutatorSet J)
    (hx5 : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → x ^ i ∈ commutatorSet J)
    (hw : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ a b : ℕ, a < 3 → b < 3 → (a ≠ 0 ∨ b ≠ 0) →
      x ^ i * (p1 ^ a * p2 ^ b) ∈ commutatorSet J) :
    ∀ g ∈ Subgroup.centralizer ({x} : Set J), x ∈ Subgroup.zpowers g → Odd (orderOf g) →
      (∀ q, q.Prime → 5 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set C := Subgroup.centralizer ({x} : Set J) with hC
  set P := Subgroup.closure ({p1, p2} : Set J) with hPdef
  have hPC : P ≤ C := by
    rw [hPdef, Subgroup.closure_le]
    rintro _ (rfl | rfl) <;> assumption
  have hPcube : ∀ z ∈ P, z ^ 3 = 1 := by
    intro z hz
    obtain ⟨a, b, -, -, rfl⟩ := mem_closure_pair p1 p2 h12 hp1o hp2o hz
    have hc : Commute p1 p2 := h12
    rw [(hc.pow_pow a b).mul_pow, ← pow_mul, ← pow_mul, mul_comm a 3, mul_comm b 3, pow_mul,
      pow_mul, hp1o, hp2o]; simp
  have hC3 : Nat.card C = 3 ^ 2 * 250000 := by rw [hcard]; norm_num
  have hsyl : ∀ s ∈ C, orderOf s = 3 → ∃ c ∈ C, ∃ a b : ℕ, a < 3 ∧ b < 3 ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      c * s * c⁻¹ = p1 ^ a * p2 ^ b := by
    intro s hs hso
    obtain ⟨c, hcC, hcP⟩ := sylow_conj_mem (p := 3) (k := 2) (m := 250000) C P hPC hC3 hP (by norm_num)
      s hs (e := 1) (by simpa using hso)
    obtain ⟨a, b, ha, hb, hab⟩ := mem_closure_pair p1 p2 h12 hp1o hp2o hcP
    refine ⟨c, hcC, a, b, ha, hb, ?_, hab⟩
    by_contra hne
    push Not at hne
    obtain ⟨rfl, rfl⟩ := hne
    simp only [pow_zero, mul_one] at hab
    have : s = 1 := by
      have := congrArg (fun z => c⁻¹ * z * c) hab
      simpa [mul_assoc] using this
    rw [this, orderOf_one] at hso
    omega
  have h9 : ∀ g ∈ C, ¬ 9 ∣ orderOf g := by
    intro g hg h9
    have hpos := orderOf_pos g
    have hord := order_pow_div g h9 hpos
    have hmem : g ^ (orderOf g / 9) ∈ C := Subgroup.pow_mem _ hg _
    obtain ⟨c, hcC, hcP⟩ := sylow_conj_mem (p := 3) (k := 2) (m := 250000) C P hPC hC3 hP
      (by norm_num) _ hmem (e := 2) (by rw [hord]; norm_num)
    have h3 := hPcube _ hcP
    have hco : orderOf (c * g ^ (orderOf g / 9) * c⁻¹) = 9 := by
      have := MulEquiv.orderOf_eq (MulAut.conj c) (g ^ (orderOf g / 9))
      rw [hord] at this
      simpa [MulAut.conj_apply] using this
    have := orderOf_dvd_of_pow_eq_one h3
    rw [hco] at this
    omega
  intro g hg hxg hodd hsmall
  have hpos := orderOf_pos g
  have hgo : orderOf g ∣ 2250000 := by
    have := orderOf_dvd_natCard (⟨g, hg⟩ : C)
    rw [← Subgroup.orderOf_coe, hcard] at this
    exact this
  have hnodd : ¬ 2 ∣ orderOf g := by
    have := Nat.odd_iff.1 hodd; omega
  have hn : orderOf g ∣ 140625 := by
    have hcop : Nat.Coprime (orderOf g) 16 :=
      Nat.Coprime.pow_right 4 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnodd))
    exact hcop.dvd_of_dvd_mul_left (by norm_num; exact hgo)
  have h5n : 5 ∣ orderOf g := by
    have := Subgroup.orderOf_dvd_natCard (Subgroup.zpowers g) hxg
    rwa [Nat.card_zpowers, hx] at this
  have hdiv : orderOf g = 5 ∨ orderOf g = 25 ∨ orderOf g = 15 :=
    order_cases _ hn h5n (h9 g hg) (h125 g hg) (fun h => hmix g hg h.1 h.2)
  rcases hdiv with h5 | h25 | h15
  · obtain ⟨i, hi1, hi4, hgi⟩ := five_pow_form x g hx h5 hxg
    rw [hgi]; exact hx5 i hi1 hi4
  · exact hA25 g hg h25 hxg
  · have hg15 : g ^ 15 = 1 := by rw [← h15]; exact pow_orderOf_eq_one g
    have h6 : orderOf (g ^ 6) = 5 := by
      rw [orderOf_pow' _ (by norm_num), h15]; norm_num
    have h10 : orderOf (g ^ 10) = 3 := by
      rw [orderOf_pow' _ (by norm_num), h15]; norm_num
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hxg
    have hm5 : g ^ (m * 5) = 1 := by
      have : (g ^ m) ^ 5 = 1 := by rw [hm]; exact (hx ▸ pow_orderOf_eq_one x)
      rw [← zpow_natCast, ← zpow_mul] at this
      simpa using this
    have hdvd : (15 : ℤ) ∣ m * 5 := by
      have := orderOf_dvd_iff_zpow_eq_one.2 hm5
      rwa [h15] at this
    have h3m : (3 : ℤ) ∣ m := by omega
    obtain ⟨m', hm'⟩ := h3m
    have hxg6 : x ∈ Subgroup.zpowers (g ^ 6) := by
      refine Subgroup.mem_zpowers_iff.2 ⟨3 * m', ?_⟩
      rw [← hm, hm', ← zpow_natCast, ← zpow_mul]
      have e : ((6 : ℕ) : ℤ) * (3 * m') = 3 * m' + 15 * m' := by ring
      rw [e, zpow_add]
      have : g ^ (15 * m') = 1 := by
        rw [show (15 * m' : ℤ) = ((15 : ℕ) : ℤ) * m' by norm_num, zpow_mul, zpow_natCast, hg15,
          one_zpow]
      rw [this, mul_one]
    obtain ⟨i, hi1, hi4, hgi⟩ := five_pow_form x (g ^ 6) hx h6 hxg6
    have hg10 : g ^ 10 ∈ C := Subgroup.pow_mem _ hg _
    obtain ⟨c, hcC, a, b, ha, hb, hab, hc⟩ := hsyl _ hg10 h10
    have hcx : c * x = x * c := Subgroup.mem_centralizer_singleton_iff.1 hcC
    have hcxi : c * x ^ i = x ^ i * c := Commute.pow_right (show Commute c x from hcx) i
    have hwit := hw i hi1 hi4 a b ha hb hab
    have hg16 : g = g ^ 6 * g ^ 10 := by
      rw [← pow_add]
      calc g = g ^ 15 * g := by rw [hg15, one_mul]
        _ = g ^ 16 := by rw [← pow_succ]
    have hxc : c⁻¹ * x ^ i * c = x ^ i := by
      rw [mul_assoc, ← hcxi]; group
    have hg' : g = c⁻¹ * (x ^ i * (p1 ^ a * p2 ^ b)) * c⁻¹⁻¹ := by
      rw [← hc]
      calc g = g ^ 6 * g ^ 10 := hg16
        _ = x ^ i * g ^ 10 := by rw [hgi]
        _ = (c⁻¹ * x ^ i * c) * g ^ 10 := by rw [hxc]
        _ = _ := by group
    rw [hg']
    exact conj_mem_commutatorSet hwit c⁻¹

end CFSG.LeanEval.Ore.LyR3
