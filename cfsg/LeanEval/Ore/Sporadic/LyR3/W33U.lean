module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import LeanEval.Ore.Sporadic.Local.Sylow
public import LeanEval.Ore.Sporadic.LyR3.W33Asm
public import CFSG.Sporadic.Recognition.LyonsAS4Local

/-!
# Generic: a cyclic subgroup `⟨z⟩` of prime order whose `p`-elements commuting with it lie in `⟨z⟩`
is a Sylow subgroup, and elements of order `p` are conjugate into it
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.W33

open Subgroup

theorem pgroup_le_zpowers {C : Type*} [Group C] [Finite C] {p : ℕ} [hp : Fact p.Prime] {z : C}
    (hz : orderOf z = p)
    (hD : ∀ y : C, y * z = z * y → (∃ a : ℕ, orderOf y = p ^ a) → y ∈ zpowers z)
    {Q : Subgroup C} (hQ : IsPGroup p Q) (hzQ : z ∈ Q) : Q ≤ zpowers z := by
  have hz1 : z ≠ 1 := by
    intro h; rw [h, orderOf_one] at hz; exact hp.out.one_lt.ne hz
  haveI : Nontrivial Q := ⟨⟨⟨z, hzQ⟩, 1, fun h => hz1 (congrArg Subtype.val h)⟩⟩
  haveI := hQ.center_nontrivial
  obtain ⟨y, hyne⟩ := exists_ne (1 : center Q)
  have hyc : ∀ q : Q, q * (y : Q) = (y : Q) * q := fun q => (mem_center_iff.1 y.2 q)
  have hy1 : ((y : Q) : C) ≠ 1 := by
    intro h
    apply hyne
    apply Subtype.ext
    apply Subtype.ext
    simpa using h
  have hyz : ((y : Q) : C) * z = z * ((y : Q) : C) := by
    have := hyc ⟨z, hzQ⟩
    exact (congrArg Subtype.val this).symm
  obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.1 hQ) (y : Q)
  have hya : orderOf ((y : Q) : C) = p ^ a := by rw [Subgroup.orderOf_coe]; exact ha
  have hyin : ((y : Q) : C) ∈ zpowers z := hD _ hyz ⟨a, hya⟩
  -- `z ∈ ⟨y⟩`
  have hzy : z ∈ zpowers ((y : Q) : C) := by
    have hle : zpowers ((y : Q) : C) ≤ zpowers z := (zpowers_le).2 hyin
    have hc : Nat.card (zpowers z) = p := by rw [Nat.card_zpowers, hz]
    have hd : Nat.card (zpowers ((y : Q) : C)) ∣ p := by
      rw [← hc]; exact Subgroup.card_dvd_of_le hle
    have hne : Nat.card (zpowers ((y : Q) : C)) ≠ 1 := by
      rw [Nat.card_zpowers]
      intro h; exact hy1 (orderOf_eq_one_iff.1 h)
    have hcy : Nat.card (zpowers ((y : Q) : C)) = p := by
      rcases (Nat.dvd_prime hp.out).1 hd with h | h
      · exact absurd h hne
      · exact h
    have heq : zpowers ((y : Q) : C) = zpowers z :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hc, hcy])
    rw [heq]; exact mem_zpowers z
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hzy
  intro q hq
  have hqz : (q : C) * z = z * q := by
    rw [← hm]
    have hcq : (q : C) * ((y : Q) : C) = ((y : Q) : C) * q := by
      have := hyc ⟨q, hq⟩
      exact congrArg Subtype.val this
    exact ((Commute.zpow_right (show Commute q ((y : Q) : C) from hcq) m)).eq
  obtain ⟨b, hb⟩ := (IsPGroup.iff_orderOf.1 hQ) ⟨q, hq⟩
  exact hD q hqz ⟨b, by rw [← Subgroup.orderOf_coe] at hb; exact hb⟩

theorem not_sq_dvd_of_cyclic {C : Type*} [Group C] [Finite C] {p : ℕ} [hp : Fact p.Prime] {z : C}
    (hz : orderOf z = p)
    (hD : ∀ y : C, y * z = z * y → (∃ a : ℕ, orderOf y = p ^ a) → y ∈ zpowers z) :
    ¬ p ^ 2 ∣ Nat.card C := by
  have hcard : Nat.card (zpowers z) = p := by rw [Nat.card_zpowers, hz]
  have hpg : IsPGroup p (zpowers z) := IsPGroup.of_card (n := 1) (by simpa using hcard)
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  have hPQ : (P : Subgroup C) ≤ zpowers z :=
    pgroup_le_zpowers hz hD P.isPGroup' (hP (mem_zpowers z))
  have hPeq : (P : Subgroup C) = zpowers z := le_antisymm hPQ hP
  have h1 := P.card_eq_multiplicity
  have hN : Nat.card C ≠ 0 := Nat.card_pos.ne'
  have h2 : Nat.card (P : Subgroup C) = p := by rw [hPeq]; exact hcard
  rw [h2] at h1
  intro hdvd
  have h3 : 2 ≤ (Nat.card C).factorization p :=
    (hp.out.pow_dvd_iff_le_factorization hN).1 hdvd
  have h4 : p ^ 1 = p ^ (Nat.card C).factorization p := by simpa using h1
  have h5 := Nat.pow_right_injective hp.out.two_le h4
  omega

theorem exists_conj_of_cyclic {C : Type*} [Group C] [Finite C] {p : ℕ} [hp : Fact p.Prime] {z u : C}
    (hz : orderOf z = p) (hu : orderOf u = p)
    (hD : ∀ y : C, y * z = z * y → (∃ a : ℕ, orderOf y = p ^ a) → y ∈ zpowers z) :
    ∃ (d : C) (m : ℕ), d * z ^ m * d⁻¹ = u := by
  have hdvd : p ∣ Nat.card C := hz ▸ orderOf_dvd_natCard z
  obtain ⟨x, hx⟩ := exists_conj_zpowers_eq hp.out hdvd (not_sq_dvd_of_cyclic hz hD) hz hu
  have hmem : u ∈ zpowers (x * z * x⁻¹) := by rw [hx]; exact mem_zpowers u
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hmem
  have h0 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.out.pos.ne')
  have hord : orderOf (x * z * x⁻¹) = p := by
    have := (MulAut.conj x).orderOf_eq z
    rw [MulAut.conj_apply] at this; rw [this, hz]
  have h1 : (x * z * x⁻¹) ^ k = (x * z * x⁻¹) ^ (k % (p : ℤ)) := by
    have := zpow_mod_orderOf (x * z * x⁻¹) k
    rw [hord] at this
    exact this.symm
  have h2 : (x * z * x⁻¹) ^ (k % (p : ℤ)) = (x * z * x⁻¹) ^ (k % (p : ℤ)).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  refine ⟨x, (k % (p : ℤ)).toNat, ?_⟩
  rw [← hk, h1, h2, conj_pow]

open CFSG.Sporadic.Recognition.LyonsSims in
theorem three_conj_gen {G : Type} [Group G] [Finite G] {z s : G} (hz : orderOf z = 3)
    (hs : s * z * s⁻¹ = z⁻¹)
    (hM : Nat.card ↥(centralizer ({z} : Set G)) = 2694384000)
    (hcent : ∀ σ : ↥(centralizer ({z} : Set G)), orderOf σ = 11 →
      Nat.card ↥(centralizer ({σ} : Set ↥(centralizer ({z} : Set G)))) ≤ 33)
    (h11 : 11 ∣ Nat.card G) (h121 : ¬ 11 ^ 2 ∣ Nat.card G)
    {u σ : G} (hu : orderOf u = 3) (hσ : orderOf σ = 11) (h : σ * u = u * σ) : IsConj u z := by
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz3 : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hdvdM : 11 ∣ Nat.card ↥(centralizer ({z} : Set G)) := by rw [hM]; norm_num
  obtain ⟨σ0', hσ0'⟩ := exists_prime_orderOf_dvd_card' (G := ↥(centralizer ({z} : Set G))) 11 hdvdM
  set σ0 : G := (σ0' : G) with hσ0def
  have hσ0o : orderOf σ0 = 11 := by rw [hσ0def, Subgroup.orderOf_coe]; exact hσ0'
  have hσ0z : σ0 * z = z * σ0 := mem_centralizer_singleton_iff.1 σ0'.2
  obtain ⟨x, k, hk0, hk11, hx⟩ := exists_conj_eq_pow (by norm_num : Nat.Prime 11) h11 h121 hσ0o hσ
  -- `u' = x u x⁻¹` commutes with `σ0`
  set u' : G := x * u * x⁻¹ with hu'def
  have hu'o : orderOf u' = 3 := by
    have := (MulAut.conj x).orderOf_eq u
    rw [MulAut.conj_apply] at this; rw [hu'def, this, hu]
  have hcomk : σ0 ^ k * u' = u' * σ0 ^ k := by
    rw [← hx, hu'def]
    calc x * σ * x⁻¹ * (x * u * x⁻¹) = x * (σ * u) * x⁻¹ := by group
      _ = x * (u * σ) * x⁻¹ := by rw [h]
      _ = x * u * x⁻¹ * (x * σ * x⁻¹) := by group
  have hcom0 : σ0 * u' = u' * σ0 := by
    obtain ⟨j, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 11)).2
        (Nat.not_dvd_of_pos_of_lt hk0 hk11))) (by norm_num : 1 < 11)
    have hσ0j : σ0 = (σ0 ^ k) ^ j := by
      rw [← pow_mul, ← pow_mod_orderOf, hσ0o, hj.2, pow_one]
    rw [hσ0j]
    exact (Commute.pow_left (show Commute (σ0 ^ k) u' from hcomk) j).eq
  -- the centraliser `D` of `σ0` and `z`
  have hg0o : orderOf (z * σ0) = 33 := by
    have hc : Commute z σ0 := hσ0z.symm
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz, hσ0o]; norm_num), hz, hσ0o]
  have hD1 : Nat.card ↥(centralizer ({σ0} : Set G) ⊓ centralizer ({z} : Set G)) ≤ 33 := by
    rw [hσ0def, card_centralizer_inf (centralizer ({z} : Set G)) σ0'] 
    exact hcent σ0' hσ0'
  set D : Subgroup G := centralizer ({σ0} : Set G) ⊓ centralizer ({z} : Set G) with hDdef
  have hg0D : z * σ0 ∈ D := by
    refine ⟨mem_centralizer_singleton_iff.2 ?_, mem_centralizer_singleton_iff.2 ?_⟩
    · rw [← mul_assoc σ0, hσ0z]
    · rw [mul_assoc, hσ0z]
  have hDcard : Nat.card D = 33 := by
    apply le_antisymm hD1
    have := Subgroup.orderOf_dvd_natCard D hg0D
    first | rw [Subgroup.orderOf_mk, hg0o] at this | rw [hg0o] at this
    exact Nat.le_of_dvd Nat.card_pos this
  have hDeq : zpowers (z * σ0) = D := by
    apply Subgroup.eq_of_le_of_card_ge ((zpowers_le).2 hg0D)
    rw [hDcard]
    rw [Nat.card_zpowers, hg0o]
  have key : ∀ y : G, y * σ0 = σ0 * y → y * z = z * y → (∃ a : ℕ, orderOf y = 3 ^ a) →
      y ∈ zpowers z := by
    intro y h1 h2 ⟨a, ha⟩
    have hyD : y ∈ D := ⟨mem_centralizer_singleton_iff.2 h1, mem_centralizer_singleton_iff.2 h2⟩
    rw [← hDeq] at hyD
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hyD
    have hy33 : y ^ 33 = 1 := by
      rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hg0o,
        pow_orderOf_eq_one, one_zpow]
    have h3a : 3 ^ a ∣ 33 := ha ▸ orderOf_dvd_of_pow_eq_one hy33
    have ha1 : a ≤ 1 := by
      by_contra hlt
      have : 3 ^ 2 ∣ 3 ^ a := pow_dvd_pow 3 (by omega)
      have := dvd_trans this h3a
      norm_num at this
    have hy3 : y ^ 3 = 1 := by
      interval_cases a
      · rw [pow_zero, orderOf_eq_one_iff] at ha; rw [ha]; simp
      · rw [pow_one] at ha; rw [← ha]; exact pow_orderOf_eq_one y
    have h33m : ((orderOf (z * σ0) : ℕ) : ℤ) ∣ 3 * m := by
      apply orderOf_dvd_iff_zpow_eq_one.2
      rw [mul_comm, zpow_mul, hm]
      simpa using hy3
    rw [hg0o] at h33m
    push_cast at h33m
    obtain ⟨m', hm'⟩ : (11 : ℤ) ∣ m := by omega
    have hg11 : (z * σ0) ^ 11 = z ^ 11 := by
      have hc : Commute z σ0 := hσ0z.symm
      have h11' : σ0 ^ 11 = 1 := by rw [← hσ0o]; exact pow_orderOf_eq_one σ0
      rw [hc.mul_pow, h11', mul_one]
    rw [← hm, hm', zpow_mul, show ((11 : ℤ)) = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast,
      hg11]
    exact zpow_mem (pow_mem (mem_zpowers z) 11) m'
  -- the centraliser `C` of `σ0` has `⟨z⟩` as Sylow 3-subgroup
  set C : Subgroup G := centralizer ({σ0} : Set G) with hCdef
  have hzC : z ∈ C := mem_centralizer_singleton_iff.2 hσ0z.symm
  have hu'C : u' ∈ C := mem_centralizer_singleton_iff.2 hcom0.symm
  set zc : ↥C := ⟨z, hzC⟩ with hzcdef
  set uc : ↥C := ⟨u', hu'C⟩ with hucdef
  have hzcO : orderOf zc = 3 := by rw [hzcdef, Subgroup.orderOf_mk]; exact hz
  have hucO : orderOf uc = 3 := by rw [hucdef, Subgroup.orderOf_mk]; exact hu'o
  have hDC : ∀ y : ↥C, y * zc = zc * y → (∃ a : ℕ, orderOf y = 3 ^ a) → y ∈ zpowers zc := by
    intro y hy ⟨a, ha⟩
    have hyσ : (y : G) * σ0 = σ0 * y := mem_centralizer_singleton_iff.1 y.2
    have hyz : (y : G) * z = z * y := congrArg Subtype.val hy
    have := key y hyσ hyz ⟨a, by rw [Subgroup.orderOf_coe]; exact ha⟩
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 this
    exact mem_zpowers_iff.2 ⟨m, Subtype.ext (by simpa [hzcdef] using hm)⟩
  obtain ⟨d, m, hd⟩ := exists_conj_of_cyclic (C := ↥C) (p := 3) hzcO hucO hDC
  have hdG : (d : G) * z ^ m * (d : G)⁻¹ = u' := by
    have := congrArg Subtype.val hd
    simpa [hzcdef, hucdef] using this
  have hconj1 : IsConj u u' := isConj_iff.2 ⟨x, rfl⟩
  have hconj2 : IsConj (z ^ m) u' := isConj_iff.2 ⟨d, hdG⟩
  have hu'1 : u' ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hu'o; omega
  have hzz : IsConj z⁻¹ z := isConj_iff.2 ⟨s⁻¹, by rw [← hs]; group⟩
  have hzm : z ^ m = z ^ (m % 3) := by rw [← hz, pow_mod_orderOf]
  refine hconj1.trans (hconj2.symm.trans ?_)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h0 | h0 | h0
  · exfalso; apply hu'1; rw [← hdG, hzm, h0]; simp
  · rw [hzm, h0, pow_one]
  · rw [hzm, h0]
    have : z ^ 2 = z⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, hz3]
    rw [this]; exact hzz

end CFSG.LeanEval.Ore.LyR3.W33
