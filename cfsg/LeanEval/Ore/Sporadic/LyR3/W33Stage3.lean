module

public import LeanEval.Ore.Sporadic.LyR3.W33S3
public import CFSG.Sporadic.Recognition.LyonsAS44McL

/-!
# Ly stage 3A (generic)
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.W33

open Subgroup CFSG.Sporadic.Recognition.LyonsSims

/-- a 3-power order is `3 ^ k` when it is odd with no prime factor above 3 -/
theorem orderOf_eq_three_pow {G : Type*} [Group G] {g : G} (hodd : Odd (orderOf g))
    (hpr : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ orderOf g) (hpos : 0 < orderOf g) :
    ∃ k : ℕ, orderOf g = 3 ^ k := by
  refine ⟨(orderOf g).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (p := 3) hpos.ne' ?_⟩
  intro d hd hdd
  have hd3 : d ≤ 3 := by
    by_contra h
    exact hpr d hd (by omega) hdd
  have hdodd : Odd d := Odd.of_dvd_nat hodd hdd
  have h2 := hd.two_le
  interval_cases d
  · exact absurd hdodd (by decide)
  · rfl

/-- elements `z ^ m` of order 3 are commutators when `z` is inverted by `s` -/
theorem mem_comm_of_inverted {G : Type*} [Group G] {z s g : G} (hs : s * z * s⁻¹ = z⁻¹)
    (hg : g ∈ zpowers z) (hg3 : orderOf g = 3) : g ∈ commutatorSet G := by
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hg
  have h3 : (z ^ m) ^ 3 = 1 := by rw [← hg3]; exact pow_orderOf_eq_one _
  have hsg : s * z ^ m * s⁻¹ = (z ^ m) ^ 2 := by
    rw [← conj_zpow, hs, inv_zpow]
    have : (z ^ m)⁻¹ = (z ^ m) ^ 2 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact h3
    exact this
  exact W33.mem_commutatorSet_of_conj_pow (g := z ^ m) (b := s) (κ := 2) (by rw [hg3]; norm_num)
    (by rw [hg3]; norm_num) (by norm_num) hsg

theorem stage3A_gen {G : Type} [Group G] [Finite G] {z s : G} (hz : orderOf z = 3)
    (hs : s * z * s⁻¹ = z⁻¹)
    (hlift : ∀ u : CentQuot z, orderOf u = 3 → ∃ w : ↥(centralizer ({z} : Set G)),
      orderOf w = 3 ∧ IsConj (QuotientGroup.mk w : CentQuot z) u)
    {g : G} (hgM : g ∈ centralizer ({z} : Set G)) (hzg : z ∈ zpowers g)
    (hodd : Odd (orderOf g)) (hpr : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ orderOf g) :
    g ∈ commutatorSet G := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz3 : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hz1 : z ≠ 1 := by
    intro h; rw [h, orderOf_one] at hz; omega
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, self_mem_centralizer_singleton z⟩ with hzcdef
  have hzc : ∀ m : ↥(centralizer ({z} : Set G)), m * zc = zc * m := fun m =>
    Subtype.ext (mem_centralizer_singleton_iff.1 m.2)
  have hzc3 : zc ^ 3 = 1 := Subtype.ext (by simpa [hzcdef] using hz3)
  obtain ⟨k, hk⟩ := orderOf_eq_three_pow hodd hpr (orderOf_pos g)
  have hg3 : g ^ 3 = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by
      by_contra hlt
      apply hne
      have : orderOf g ∣ 3 := by
        rw [hk]
        interval_cases k <;> norm_num
      exact orderOf_dvd_iff_pow_eq_one.1 this
    -- `H = g ^ 3 ^ (k - 1)` has order 3 and generates `⟨z⟩`
    set H : G := g ^ 3 ^ (k - 1) with hH
    have hHo : orderOf H = 3 := by
      rw [hH, orderOf_pow' _ (by positivity), hk, Nat.gcd_eq_right (pow_dvd_pow 3 (by omega)),
        Nat.pow_div (by omega) (by norm_num)]
      all_goals (first | done | (rw [show k - (k - 1) = 1 by omega]; done) | (rw [show k - (k - 1) = 1 by omega]; norm_num))
    have hzH : z ∈ zpowers H := by
      obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hzg
      have h1 : g ^ (m * 3) = 1 := by
        rw [zpow_mul, hm]; simpa using hz3
      have h2 : ((orderOf g : ℕ) : ℤ) ∣ m * 3 := orderOf_dvd_iff_zpow_eq_one.2 h1
      have h3 : ((3 ^ (k - 1) : ℕ) : ℤ) ∣ m := by
        rw [hk] at h2
        have h4 : (3 : ℤ) * ((3 ^ (k - 1) : ℕ) : ℤ) ∣ 3 * m := by
          have : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
            push_cast; rw [← pow_succ']; congr 1; omega
          rw [this] at h2
          simpa [mul_comm] using h2
        exact Int.dvd_of_mul_dvd_mul_left (by norm_num) h4
      obtain ⟨t, ht⟩ := h3
      refine mem_zpowers_iff.2 ⟨t, ?_⟩
      rw [← hm, ht, hH, ← zpow_natCast, ← zpow_mul]
    have hHz : H ∈ zpowers z := by
      have hle : zpowers z ≤ zpowers H := (zpowers_le).2 hzH
      have heq : zpowers z = zpowers H :=
        Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hz, hHo])
      rw [heq]; exact mem_zpowers H
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hHz
    set h : G := g ^ 3 ^ (k - 2) with hhdef
    have hhM : h ∈ centralizer ({z} : Set G) := pow_mem hgM _
    set hm : ↥(centralizer ({z} : Set G)) := ⟨h, hhM⟩ with hmdef
    have hmH : hm ^ 3 = zc ^ i := by
      apply Subtype.ext
      show h ^ 3 = (zc ^ i : ↥(centralizer ({z} : Set G))).1
      rw [Subgroup.coe_zpow]
      show h ^ 3 = z ^ i
      rw [hi, hH, hhdef, ← pow_mul, ← pow_succ]
      congr 2
      omega
    have hq : (QuotientGroup.mk hm : CentQuot z) ^ 3 = 1 := by
      rw [← QuotientGroup.mk_pow, hmH]
      exact (QuotientGroup.eq_one_iff _).2 (zpow_mem (mem_zpowers zc) i)
    have hm1 := cube_one_of_quot zc hzc hzc3 hlift hq
    have hm3 : h ^ 3 = 1 := by
      have := congrArg Subtype.val hm1
      simpa [hmdef] using this
    have hHh : h ^ 3 = H := by
      rw [hhdef, hH, ← pow_mul, ← pow_succ]
      congr 2
      omega
    rw [hHh] at hm3
    rw [hm3, orderOf_one] at hHo
    omega
  have hgo : orderOf g = 3 := by
    refine orderOf_eq_prime hg3 fun h1 => ?_
    rw [h1, zpowers_one_eq_bot, Subgroup.mem_bot] at hzg
    exact hz1 hzg
  have hgz : g ∈ zpowers z := by
    have hle : zpowers z ≤ zpowers g := (zpowers_le).2 hzg
    have heq : zpowers z = zpowers g :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hz, hgo])
    rw [heq]; exact mem_zpowers g
  exact mem_comm_of_inverted hs hgz hgo

theorem factorization_three_eq {n : ℕ} (hn : n ≠ 0) (h7 : 3 ^ 7 ∣ n) (h8 : ¬ 3 ^ 8 ∣ n) :
    n.factorization 3 = 7 := by
  have hp : Nat.Prime 3 := by norm_num
  have a := (hp.pow_dvd_iff_le_factorization hn).1 h7
  have b : ¬ 8 ≤ n.factorization 3 := fun h => h8 ((hp.pow_dvd_iff_le_factorization hn).2 h)
  omega

/-- every 3-element of `G` is conjugate into `M = C(z)`, when a Sylow 3-subgroup of `M` is Sylow in `G` -/
theorem exists_conj_into_M {G : Type} [Group G] [Finite G] {z : G}
    (hM7 : 3 ^ 7 ∣ Nat.card ↥(centralizer ({z} : Set G)))
    (hM8 : ¬ 3 ^ 8 ∣ Nat.card G) (hMG : Nat.card ↥(centralizer ({z} : Set G)) ∣ Nat.card G)
    {v : G} (hv : IsPGroup 3 (zpowers v)) : ∃ c : G, c⁻¹ * v * c ∈ centralizer ({z} : Set G) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hMne : Nat.card ↥(centralizer ({z} : Set G)) ≠ 0 := Nat.card_pos.ne'
  have hGne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hM8' : ¬ 3 ^ 8 ∣ Nat.card ↥(centralizer ({z} : Set G)) := fun h => hM8 (h.trans hMG)
  have hG7 : 3 ^ 7 ∣ Nat.card G := hM7.trans hMG
  have f1 := factorization_three_eq hMne hM7 hM8'
  have f2 := factorization_three_eq hGne hG7 hM8
  obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := ↥(centralizer ({z} : Set G)))
  have hS := S.card_eq_multiplicity
  set P : Subgroup G := (S : Subgroup ↥(centralizer ({z} : Set G))).map (centralizer ({z} : Set G)).subtype
    with hP
  have hPc : Nat.card P = 3 ^ (Nat.card G).factorization 3 := by
    rw [hP, Subgroup.card_map_of_injective (centralizer ({z} : Set G)).subtype_injective, hS, f1, f2]
  obtain ⟨c, hc⟩ := CFSG.Sporadic.Recognition.McLAS.exists_conj_mem_sylow P hPc hv
  refine ⟨c, ?_⟩
  obtain ⟨x, -, hx⟩ := hc
  rw [← hx]
  exact x.2

theorem no27_gen {G : Type} [Group G] [Finite G] {z : G} (hz : orderOf z = 3)
    (hM7 : 3 ^ 7 ∣ Nat.card ↥(centralizer ({z} : Set G)))
    (hM8 : ¬ 3 ^ 8 ∣ Nat.card G) (hMG : Nat.card ↥(centralizer ({z} : Set G)) ∣ Nat.card G)
    (hlift : ∀ u : CentQuot z, orderOf u = 3 → ∃ w : ↥(centralizer ({z} : Set G)),
      orderOf w = 3 ∧ IsConj (QuotientGroup.mk w : CentQuot z) u)
    (hmcl : ∀ x : CentQuot z, (∃ a : ℕ, orderOf x = 3 ^ a) → x ^ 9 = 1) :
    ∀ g : G, orderOf g ≠ 27 := by
  intro g hg
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hv : IsPGroup 3 (zpowers g) :=
    IsPGroup.of_card (n := 3) (by rw [Nat.card_zpowers, hg]; norm_num)
  obtain ⟨c, hc⟩ := exists_conj_into_M hM7 hM8 hMG hv
  set g' := c⁻¹ * g * c with hg'
  have hg'o : orderOf g' = 27 := by
    have := (MulAut.conj c⁻¹).orderOf_eq g
    rw [MulAut.conj_apply] at this
    rw [hg', show c⁻¹ * g * c = c⁻¹ * g * c⁻¹⁻¹ by group, this, hg]
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, self_mem_centralizer_singleton z⟩ with hzcdef
  have hzc : ∀ m : ↥(centralizer ({z} : Set G)), m * zc = zc * m := fun m =>
    Subtype.ext (mem_centralizer_singleton_iff.1 m.2)
  have hzc3 : zc ^ 3 = 1 := Subtype.ext (by
    have : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
    simpa [hzcdef] using this)
  set gm : ↥(centralizer ({z} : Set G)) := ⟨g', hc⟩ with hgm
  have hgmo : orderOf gm = 27 := by rw [hgm, Subgroup.orderOf_mk]; exact hg'o
  -- the image of `gm` in `M/⟨z⟩` is a 3-element, so its 9th power is trivial
  have h3a : ∃ a : ℕ, orderOf (QuotientGroup.mk gm : CentQuot z) = 3 ^ a := by
    have hd : orderOf (QuotientGroup.mk gm : CentQuot z) ∣ 27 := by
      rw [← hgmo]; exact orderOf_map_dvd (QuotientGroup.mk' _) gm
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).1
      (show orderOf (QuotientGroup.mk gm : CentQuot z) ∣ 3 ^ 3 by simpa using hd)
    exact ⟨a, ha⟩
  have h9 := hmcl _ h3a
  -- `h = gm ^ 3` has `h ^ 3 = gm ^ 9 ≠ 1` but `(mk h) ^ 3 = 1`
  have hq : (QuotientGroup.mk (gm ^ 3) : CentQuot z) ^ 3 = 1 := by
    have e : (QuotientGroup.mk (gm ^ 3) : CentQuot z) = (QuotientGroup.mk gm : CentQuot z) ^ 3 :=
      QuotientGroup.mk_pow _ _ _
    rw [e, ← pow_mul]
    exact h9
  have := cube_one_of_quot zc hzc hzc3 hlift hq
  rw [← pow_mul] at this
  have h27 : orderOf gm ∣ 9 := orderOf_dvd_iff_pow_eq_one.2 (by simpa using this)
  rw [hgmo] at h27
  omega

theorem stage3B_gen {G : Type*} [Group G] [Finite G] {y s : G} (hy : orderOf y = 3)
    (hs : s * y * s⁻¹ = y⁻¹) (w9 : ∀ g : G, orderOf g = 9 → g ∈ commutatorSet G)
    (no27 : ∀ g : G, orderOf g ≠ 27) {g : G} (hzg : y ∈ zpowers g)
    (hodd : Odd (orderOf g)) (hpr : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ orderOf g) :
    g ∈ commutatorSet G := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hy1 : y ≠ 1 := by
    intro h; rw [h, orderOf_one] at hy; omega
  obtain ⟨k, hk⟩ := orderOf_eq_three_pow hodd hpr (orderOf_pos g)
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exfalso
      have : g = 1 := orderOf_eq_one_iff.1 (by simpa using hk)
      rw [this, zpowers_one_eq_bot, Subgroup.mem_bot] at hzg
      exact hy1 hzg
    · have hgo : orderOf g = 3 := by simpa using hk
      have hgz : g ∈ zpowers y := by
        have hle : zpowers y ≤ zpowers g := (zpowers_le).2 hzg
        have heq : zpowers y = zpowers g :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hy, hgo])
        rw [heq]; exact mem_zpowers g
      exact mem_comm_of_inverted hs hgz hgo
    · exact w9 g (by simpa using hk)
  · exfalso
    apply no27 (g ^ 3 ^ (k - 3))
    rw [orderOf_pow' _ (by positivity), hk, Nat.gcd_eq_right (pow_dvd_pow 3 (by omega)),
      Nat.pow_div (by omega) (by norm_num)]
    rw [show k - (k - 3) = 3 by omega]

end CFSG.LeanEval.Ore.LyR3.W33
