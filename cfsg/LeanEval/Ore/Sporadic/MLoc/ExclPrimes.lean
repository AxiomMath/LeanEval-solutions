module

public import LeanEval.Ore.Sporadic.MLoc.ExclSplit
public import LeanEval.Ore.Sporadic.Local.Sylow
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.NormNum.Prime

/-!
# `XNot p` for `p = 17, 19, 23, 29, 31, 41, 47, 59, 71` from `HBigPair`

`HBigPair` (named residual, CTblLib): no element of `M` has order divisible by two distinct primes
of `P = {17,19,23,29,31,41,47,59,71}`.  With `X2`, `X7`, `X11` (proved), `X5`, `X13`, and `3 ∤ o`
(assumed, as in `XNot`), the order of a candidate divisible by `p ∈ P` is a power of `p`, hence `p`
(`p² ∤ |M|`).  For `p ∈ {29, 41, 59, 71}` this is excluded by `Cand`; for `p ∈ {17,19,23,31,47}`,
`p ∣ |B|` gives an element of order `p` in `C(tGmat)`; by Sylow `g` is conjugate to a power of it, so a
conjugate of `tGmat` commutes with `g`, contradicting `NoInvol`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.Monster.Existence CFSG.Open CFSG.Monster.Tri
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

@[expose] def bigPrimes : Finset ℕ := {17, 19, 23, 29, 31, 41, 47, 59, 71}

/-- **named residual**: no element of `M` has order divisible by two distinct primes of `bigPrimes` -/
@[expose] def HBigPair : Prop :=
  ∀ g : Gmat, ∀ p ∈ bigPrimes, ∀ q ∈ bigPrimes, p ∣ orderOf g → q ∣ orderOf g → p = q

theorem prime_dvd_monster (r : ℕ) (hr : r.Prime)
    (h : r ∣ 3 ^ 20 * (2 ^ 46 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 *
      47 * 59 * 71)) :
    r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r ∈ bigPrimes := by
  have e : ∀ a n : ℕ, a.Prime → n ≠ 0 → (r ∣ a ^ n ↔ r = a) := fun a n ha hn => by
    rw [← Nat.prime_dvd_prime_iff_eq hr ha]
    exact ⟨hr.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self a hn)⟩
  have f : ∀ a : ℕ, a.Prime → (r ∣ a ↔ r = a) := fun a ha => Nat.prime_dvd_prime_iff_eq hr ha
  simp only [hr.dvd_mul, e 3 20 (by norm_num) (by norm_num), e 2 46 (by norm_num) (by norm_num),
    e 5 9 (by norm_num) (by norm_num), e 7 6 (by norm_num) (by norm_num),
    e 11 2 (by norm_num) (by norm_num), e 13 3 (by norm_num) (by norm_num),
    f 17 (by norm_num), f 19 (by norm_num), f 23 (by norm_num), f 29 (by norm_num),
    f 31 (by norm_num), f 41 (by norm_num), f 47 (by norm_num), f 59 (by norm_num),
    f 71 (by norm_num)] at h
  simp only [bigPrimes, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem sq_not_dvd_Gmat {p : ℕ} (hp : p ∈ bigPrimes) : ¬ p ^ 2 ∣ Nat.card Gmat := by
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  simp only [bigPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [monsterOrder]

/-- under `HBigPair` (and `X5`, `X13`, `3 ∤ o`), the order of a candidate divisible by `p ∈ P` is `p` -/
theorem order_eq_of_bigpair (hbp : HBigPair) (x5 : XNot 5) (x13 : XNot 13) {g : Gmat}
    (hg : Cand g) (h3 : ¬ 3 ∣ orderOf g) {p : ℕ} (hp : p ∈ bigPrimes) (hpo : p ∣ orderOf g) :
    orderOf g = p := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hpp : p.Prime := by
    simp only [bigPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : Nat.card Gmat = 3 ^ 20 * (2 ^ 46 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71) := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [monsterOrder]
  have hdvd : orderOf g ∣ Nat.card Gmat := orderOf_dvd_natCard g
  have hall : ∀ {r : ℕ}, r.Prime → r ∣ orderOf g → r = p := by
    intro r hr hro
    have := prime_dvd_monster r hr (hcard ▸ hro.trans hdvd)
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hr'
    · exact absurd hro (X2 g hg h3)
    · exact absurd hro h3
    · exact absurd hro (x5 g hg h3)
    · exact absurd hro (X7 g hg h3)
    · exact absurd hro (X11 g hg h3)
    · exact absurd hro (x13 g hg h3)
    · exact hbp g r hr' p hp hro hpo
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = p ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos g).ne' hall⟩
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    rw [hk] at hpo
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hpo)
  have hk1 : k < 2 := by
    by_contra hge
    push Not at hge
    apply sq_not_dvd_Gmat hp
    exact (pow_dvd_pow p hge).trans (hk ▸ hdvd)
  have : k = 1 := by omega
  rw [hk, this, pow_one]

/-- Sylow: an element of order `p` (`p ∣ |B|`, `p² ∤ |M|`) commutes with a conjugate of `tGmat` -/
theorem false_of_sylow_cgen {p : ℕ} (hp : p.Prime) (hB : p ∣ 2 * monsterBabyOrder)
    (hnd : ¬ p ^ 2 ∣ Nat.card Gmat) {g : Gmat} (hg : NoInvol g) (ho : orderOf g = p) : False := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact p.Prime := ⟨hp⟩
  set C := Subgroup.centralizer ({tGmat} : Set Gmat) with hC
  have hcard : Nat.card C = 2 * monsterBabyOrder := natCard_centralizer_tStar
  obtain ⟨y0, hy0⟩ := exists_prime_orderOf_dvd_card' (G := ↥C) p (by rw [hcard]; exact hB)
  have hy0' : orderOf (y0 : Gmat) = p := by rw [← hy0]; exact Subgroup.orderOf_coe y0
  have hdvdM : p ∣ Nat.card Gmat := by
    have : p ∣ Nat.card C := by rw [hcard]; exact hB
    exact this.trans (Subgroup.card_subgroup_dvd_card C)
  obtain ⟨x, k, -, -, hx⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow hp hdvdM hnd hy0' ho
  have hyk : (y0 : Gmat) ^ k ∈ C := Subgroup.pow_mem C y0.2 k
  have hcomm := Subgroup.mem_centralizer_singleton_iff.1 hyk
  rw [← hx] at hcomm
  -- hcomm : (x g x⁻¹) * t = t * (x g x⁻¹)
  have hw2 : orderOf (x⁻¹ * tGmat * x) = 2 := by
    have := orderOf_injective (MulAut.conj x⁻¹).toMonoidHom (MulAut.conj x⁻¹).injective tGmat
    simpa [MulAut.conj_apply, CFSG.Monster.Tri.orderOf_tGmat] using this
  refine hg _ hw2 ?_
  calc x⁻¹ * tGmat * x * g = x⁻¹ * (tGmat * (x * g * x⁻¹)) * x := by group
    _ = x⁻¹ * ((x * g * x⁻¹) * tGmat) * x := by rw [hcomm]
    _ = g * (x⁻¹ * tGmat * x) := by group

/-- **`XNot p`** for `p ∈ {17,19,23,29,31,41,47,59,71}`, from `HBigPair`, `X5`, `X13` -/
theorem xnot_of_bigpair (hbp : HBigPair) (x5 : XNot 5) (x13 : XNot 13) {p : ℕ}
    (hp : p ∈ bigPrimes) : XNot p := by
  intro g hg h3 hpo
  have ho := order_eq_of_bigpair hbp x5 x13 hg h3 hp hpo
  have hnd := sq_not_dvd_Gmat hp
  obtain ⟨hni, h7b, hgr, h27, h29, h41, h59, h71⟩ := hg
  simp only [bigPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact false_of_sylow_cgen (by norm_num) (by norm_num [monsterBabyOrder]) hnd hni ho
  · exact false_of_sylow_cgen (by norm_num) (by norm_num [monsterBabyOrder]) hnd hni ho
  · exact false_of_sylow_cgen (by norm_num) (by norm_num [monsterBabyOrder]) hnd hni ho
  · exact h29 ho
  · exact false_of_sylow_cgen (by norm_num) (by norm_num [monsterBabyOrder]) hnd hni ho
  · exact h41 ho
  · exact false_of_sylow_cgen (by norm_num) (by norm_num [monsterBabyOrder]) hnd hni ho
  · exact h59 ho
  · exact h71 ho

/-- **Assembly with `HBigPair`**: `no_cand_of_split` with the nine prime pieces replaced by `HBigPair` -/
theorem no_cand_of_bigpair (hcore : ThreeBCore) (x3 : X3root) (x9 : X9) (x5 : XNot 5)
    (x13 : XNot 13) (hbp : HBigPair) : ∀ g : Gmat, ¬ Cand g :=
  no_cand_of_split hcore x3 x9 x5 x13
    (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes])) (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes]))
    (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes])) (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes]))
    (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes])) (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes]))
    (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes])) (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes]))
    (xnot_of_bigpair hbp x5 x13 (by simp [bigPrimes]))

end CFSG.LeanEval.Ore.M
