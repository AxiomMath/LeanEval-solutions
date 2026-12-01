module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Sylow facts for primes exactly dividing the group order

If `p ∥ |G|` then all subgroups of order `p` are conjugate (`exists_conj_zpowers_eq`), every
element of order `p` is conjugate to a non-trivial power of a fixed `t` (`exists_conj_eq_pow`),
and every element of order divisible by `p` has a conjugate in `C(t)` (`exists_conj_mem_centralizer`).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- If `p ∣ orderOf g`, then `g ^ (orderOf g / p)` has order `p`. -/
theorem orderOf_pow_div_prime {g : G} {p : ℕ} (hp : p.Prime) (hpd : p ∣ orderOf g)
    (hfin : IsOfFinOrder g) : orderOf (g ^ (orderOf g / p)) = p := by
  obtain ⟨k, hk⟩ := hpd
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have := hfin.orderOf_pos
      rw [mul_zero] at hk; omega
    · exact h
  have hd : orderOf g / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.pos]
  rw [hd, orderOf_pow' _ hk0.ne', Nat.gcd_eq_right ⟨p, by rw [hk, mul_comm]⟩, hk,
    Nat.mul_div_cancel _ hk0]

/-- Two subgroups of order `p` in a group whose order is exactly divisible by `p` are conjugate. -/
theorem exists_conj_zpowers_eq [Finite G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {t g : G} (ht : orderOf t = p) (hg : orderOf g = p) :
    ∃ x : G, Subgroup.zpowers (x * t * x⁻¹) = Subgroup.zpowers g := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card G).factorization p :=
      (hp.pow_dvd_iff_le_factorization hN).1 (by simpa using hdvd)
    by_contra hne
    exact hnd ((hp.pow_dvd_iff_le_factorization hN).2 (by omega))
  -- a Sylow subgroup containing `zpowers a`, equal to it
  have key : ∀ a : G, orderOf a = p → ∃ P : Sylow p G, (P : Subgroup G) = Subgroup.zpowers a := by
    intro a ha
    have hcard : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha]
    have hpg : IsPGroup p (Subgroup.zpowers a) := IsPGroup.of_card (n := 1) (by simpa using hcard)
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    refine ⟨P, ?_⟩
    symm
    apply Subgroup.eq_of_le_of_card_ge hP
    rw [hcard, Sylow.card_eq_multiplicity, hfac]; simp
  obtain ⟨Pt, hPt⟩ := key t ht
  obtain ⟨Pg, hPg⟩ := key g hg
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G Pt Pg
  refine ⟨x, ?_⟩
  have h1 : (x • Pt : Sylow p G).toSubgroup = Subgroup.zpowers (x * t * x⁻¹) := by
    rw [Sylow.coe_subgroup_smul]
    ext y
    rw [hPt, Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
      exact Subgroup.mem_zpowers_iff.2 ⟨k, by simp [MulAut.conj_apply, conj_zpow]⟩
    · intro hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      exact ⟨t ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) _,
        by simp [MulAut.conj_apply, conj_zpow]⟩
  rw [← h1, hx]; exact hPg

/-- L3(a): every element of order `p` is conjugate to a nontrivial power of `t`. -/
theorem exists_conj_eq_pow [Finite G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {t g : G} (ht : orderOf t = p) (hg : orderOf g = p) :
    ∃ (x : G) (k : ℕ), 0 < k ∧ k < p ∧ x * g * x⁻¹ = t ^ k := by
  obtain ⟨x, hx⟩ := exists_conj_zpowers_eq hp hdvd hnd hg ht
  have hmem : x * g * x⁻¹ ∈ Subgroup.zpowers t := by
    rw [← hx]; exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk' : x * g * x⁻¹ = t ^ (k % (p : ℤ)).toNat := by
    have h0 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← hk, ← ht, zpow_mod_orderOf]
  have hlt : (k % (p : ℤ)).toNat < p := by
    have := Int.emod_lt_of_pos k hp0
    omega
  refine ⟨x, (k % (p : ℤ)).toNat, ?_, hlt, hk'⟩
  by_contra h0
  have h0' : (k % (p : ℤ)).toNat = 0 := by omega
  rw [h0', pow_zero] at hk'
  have : g = 1 := by
    have h2 : x⁻¹ * (x * g * x⁻¹) * x = g := by group
    rw [← h2, hk']; group
  rw [this, orderOf_one] at hg
  exact hp.one_lt.ne hg

/-- L3(b): every element whose order is divisible by `p` has a conjugate centralising `t`. -/
theorem exists_conj_mem_centralizer [Finite G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {t : G} (ht : orderOf t = p) (g : G) (hgp : p ∣ orderOf g) :
    ∃ x : G, x * g * x⁻¹ ∈ Subgroup.centralizer {t} := by
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  set g' := g ^ (orderOf g / p) with hg'
  have hog' : orderOf g' = p := orderOf_pow_div_prime hp hgp hfin
  obtain ⟨x, hx⟩ := exists_conj_zpowers_eq hp hdvd hnd hog' ht
  -- hx : zpowers (x * g' * x⁻¹) = zpowers t, so t is a power of x g' x⁻¹
  have htm : t ∈ Subgroup.zpowers (x * g' * x⁻¹) := by rw [hx]; exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 htm
  refine ⟨x, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.1 hy, ← hk]
  have hc : Commute (x * g * x⁻¹) (x * g' * x⁻¹) := by
    have : Commute g g' := (Commute.refl g).pow_right _
    simpa [Commute, SemiconjBy, mul_assoc] using this.map (MulAut.conj x).toMonoidHom
  exact (hc.zpow_right k).eq.symm

end CFSG.LeanEval.Ore
