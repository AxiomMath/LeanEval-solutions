module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import LeanEval.Ore.Sporadic.Local.Sylow
public import LeanEval.Ore.Sporadic.Local.Absorb

/-!
# Cyclic Sylow `p`-subgroup: the local lemma without any word

For a finite simple non-abelian `G` with `p ∥ |G|` and `t` of order `p`:
* Burnside: some `n` acts on `⟨t⟩` by a non-trivial power (`exists_normalizer_pow`);
* so every `t ^ i` is a commutator (`pow_mem_commutatorSet`, L1 with `K = 1`);
* a rooted `g` all of whose prime divisors except `p` fail to commute with `t` is a power of `t`.
-/

public section

namespace CFSG.LeanEval.Ore.CycSyl

variable {G : Type*} [Group G]

theorem exists_normalizer_pow [Finite G] [IsSimpleGroup G] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) (hG : Nat.card G ≠ p) {t : G} (ht : orderOf t = p) :
    ∃ (n : G) (m : ℕ), 0 < m ∧ m < p ∧ n * t * n⁻¹ = t ^ (m + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card G := ht ▸ orderOf_dvd_natCard t
  have hN : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card G).factorization p :=
      (hp.pow_dvd_iff_le_factorization hN).1 (by simpa using hdvd)
    by_contra hne
    exact hnd ((hp.pow_dvd_iff_le_factorization hN).2 (by omega))
  have hcard : Nat.card (Subgroup.zpowers t) = p := by rw [Nat.card_zpowers, ht]
  have hpg : IsPGroup p (Subgroup.zpowers t) := IsPGroup.of_card (n := 1) (by simpa using hcard)
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  have hPeq : (P : Subgroup G) = Subgroup.zpowers t := by
    symm
    apply Subgroup.eq_of_le_of_card_ge hP
    rw [hcard, Sylow.card_eq_multiplicity, hfac]; simp
  by_contra hcon
  push Not at hcon
  have hcen : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    intro n hn
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hy' : y ∈ Subgroup.zpowers t := hPeq ▸ hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy'
    have hnt : n * t * n⁻¹ ∈ Subgroup.zpowers t := by
      have := (Subgroup.mem_normalizer_iff.1 hn t).1 (hPeq ▸ Subgroup.mem_zpowers t)
      rwa [hPeq] at this
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hnt
    have hi' : n * t * n⁻¹ = t ^ (i % (p : ℤ)).toNat := by
      have h0 : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.pos.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← hi, ← ht, zpow_mod_orderOf]
    have hlt : (i % (p : ℤ)).toNat < p := by
      have h0 : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.pos.ne')
      have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < p by exact_mod_cast hp.pos)
      zify
      rw [Int.toNat_of_nonneg h0]
      exact h1
    set r := (i % (p : ℤ)).toNat
    have hr1 : r = 1 := by
      by_contra hr
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0, pow_zero] at hi'
        have : t = 1 := by
          have h2 : n⁻¹ * (n * t * n⁻¹) * n = t := by group
          rw [← h2, hi']; group
        rw [this, orderOf_one] at ht
        exact hp.one_lt.ne ht
      · exact hcon n (r - 1) (by omega) (by omega) (by rw [hi']; congr 1; omega)
    rw [hr1, pow_one] at hi'
    have hc : Commute t n := by
      have : n * t = t * n := by
        have := congrArg (· * n) hi'
        simpa [mul_assoc] using this
      exact this.symm
    exact (hc.zpow_left j).eq
  set φ := MonoidHom.transferSylow P hcen
  have hK := MonoidHom.ker_transferSylow_isComplement' P hcen
  have hnorm : φ.ker.Normal := MonoidHom.normal_ker φ
  have hmul := hK.card_mul
  haveI := hnorm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with h | h
  · rw [h, Subgroup.card_bot, hPeq, hcard] at hmul
    simp at hmul
    exact hG hmul.symm
  · rw [h, hPeq, hcard] at hmul
    have : Nat.card (⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [this] at hmul
    have h1 : 0 < Nat.card G := Nat.card_pos
    nlinarith [hp.two_le]

/-- Ore for elements of order `p` with `p ∥ |G|`, `G` finite simple non-abelian. -/
theorem mem_commutatorSet_of_orderOf [Finite G] [IsSimpleGroup G] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) (hG : Nat.card G ≠ p) {g : G} (hg : orderOf g = p) :
    g ∈ commutatorSet G := by
  obtain ⟨n, m, h0, hlt, hn⟩ := exists_normalizer_pow hp hnd hG hg
  have hcop : Nat.Coprime m p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    (Nat.not_dvd_of_pos_of_lt h0 hlt)))
  have := pow_mul_mem_commutatorSet (⊥ : Subgroup G) g n p m hp hg hn hcop
    (by intro k hk; rw [(Subgroup.mem_bot).1 hk]; simp)
    (by intro k hk; rw [(Subgroup.mem_bot).1 hk]; simp)
    (by intro k hk; exact ⟨1, one_mem _, 1, one_mem _, by simp [(Subgroup.mem_bot).1 hk]⟩) 1 1 (one_mem _)
  simpa using this

end CFSG.LeanEval.Ore.CycSyl
