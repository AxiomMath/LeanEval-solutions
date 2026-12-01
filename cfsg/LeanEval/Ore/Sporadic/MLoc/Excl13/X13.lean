module

public import LeanEval.Ore.Sporadic.MLoc.Excl13.Facts
public import LeanEval.Ore.Sporadic.MLoc.Excl13.No169
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON11_13.D13Core

/-!
# `X13` from the extended residual `HBigPair13`

`HBigPair13` (named residual, CTblLib): no element of `M` has order divisible by two distinct primes
of `{13, 17, 19, 23, 29, 31, 41, 47, 59, 71}`.  (`169 ∤ o` is proved: the Sylow 13-subgroup
`⟨genD13W0, genD13W1, genD13W2⟩` is Heisenberg of exponent 13.)

With `X2, X7, X11` (proved), `X5`, `3 ∤ o` and this, a candidate with `13 ∣ o` has `o = 13`; every
element of order 13 commutes with an involution (`exists_involution_comm_of_order13`), so `g`
commutes with an involution, contradicting `NoInvol`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.Open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.AGLEmbedding.Norton.GenD13

/-- The set `bigPrimes` extended by the prime 13. -/
@[expose] def bigPrimes13 : Finset ℕ := insert 13 bigPrimes

/-- **named residual** (extends `HBigPair` by the prime 13); `169 ∤ o` is proved (`no_169`) -/
@[expose] def HBigPair13 : Prop :=
  ∀ g : Gmat, ∀ p ∈ bigPrimes13, ∀ q ∈ bigPrimes13, p ∣ orderOf g → q ∣ orderOf g → p = q

/-- `HBigPair13` implies `HBigPair`. -/
theorem HBigPair13.toBigPair (h : HBigPair13) : HBigPair := fun g p hp q hq =>
  h g p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)

/-- the Sylow 13-subgroup `⟨genD13W0, genD13W1, genD13W2⟩` has exponent 13: no element of order 169 -/
theorem orderOf_ne_169_Gmat (z : Gmat) : orderOf z ≠ 169 := by
  obtain ⟨hg13, hd13, hc13, hcg, hcd, hdg', hc1, -⟩ :=
    CFSG.AGLEmbedding.Norton.MON11_13.d13_gw_facts
  exact orderOf_ne_169 (g := gw genD13W0) (d := gw genD13W2) (c := gw genD13W1) hcg hcd hdg' hc13
    hg13 hd13 hc1 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteen.factorization_Gmat_thirteen z

/-- No element of `Gmat` has order divisible by `169`. -/
theorem no_169 (g : Gmat) : ¬ 169 ∣ orderOf g := by
  intro h
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hn : orderOf g / 169 ∣ orderOf g := Nat.div_dvd_of_dvd h
  have hpos : orderOf g / 169 ≠ 0 := by
    have := orderOf_pos g
    have := Nat.div_pos (Nat.le_of_dvd this h) (by norm_num : 0 < 169)
    omega
  apply orderOf_ne_169_Gmat (g ^ (orderOf g / 169))
  rw [orderOf_pow_of_dvd hpos hn, Nat.div_div_self h (orderOf_pos g).ne']

/-- `XNot 13` follows from `HBigPair13` and `XNot 5`. -/
theorem xnot13_of_bigpair13 (hbp : HBigPair13) (x5 : XNot 5) : XNot 13 := by
  intro g hg h3 h13
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hcard : Nat.card Gmat = 3 ^ 20 * (2 ^ 46 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71) := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [monsterOrder]
  have hdvd : orderOf g ∣ Nat.card Gmat := orderOf_dvd_natCard g
  have h13m : (13 : ℕ) ∈ bigPrimes13 := Finset.mem_insert_self _ _
  have hall : ∀ {r : ℕ}, r.Prime → r ∣ orderOf g → r = 13 := by
    intro r hr hro
    have := prime_dvd_monster r hr (hcard ▸ hro.trans hdvd)
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hr'
    · exact absurd hro (X2 g hg h3)
    · exact absurd hro h3
    · exact absurd hro (x5 g hg h3)
    · exact absurd hro (X7 g hg h3)
    · exact absurd hro (X11 g hg h3)
    · rfl
    · exact hbp g r (Finset.mem_insert_of_mem hr') 13 h13m hro h13
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = 13 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos g).ne' hall⟩
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    rw [hk] at h13
    exact absurd (Nat.dvd_one.1 h13) (by norm_num)
  have hk1 : k < 2 := by
    by_contra hge
    push Not at hge
    exact no_169 g (by rw [hk]; exact (pow_dvd_pow 13 hge))
  have hk' : k = 1 := by omega
  have ho : orderOf g = 13 := by rw [hk, hk', pow_one]
  obtain ⟨w, hw2, hwc⟩ := exists_involution_comm_of_order13 (y := g) ho
  exact hg.1 w hw2 hwc

/-- **Assembly with `HBigPair13`**: all of `X13, X17, …, X71` from the single residual -/
theorem no_cand_of_bigpair13 (hcore : ThreeBCore) (x3 : X3root) (x9 : X9) (x5 : XNot 5)
    (hbp : HBigPair13) : ∀ g : Gmat, ¬ Cand g :=
  no_cand_of_bigpair hcore x3 x9 x5 (xnot13_of_bigpair13 hbp x5) hbp.toBigPair

end CFSG.LeanEval.Ore.M
