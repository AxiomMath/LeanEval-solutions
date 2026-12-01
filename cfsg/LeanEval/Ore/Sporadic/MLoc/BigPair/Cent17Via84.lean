module

public import LeanEval.Ore.GroupTheory.Centralizer
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block84
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17E51
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17E68
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17E119
public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17Primes
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17D16
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17D9
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17D49

/-!
# `13 ∤ |C(y)|` for `y` of order `17`, via `84 ∣ |C(y)|`

Route avoiding `169 ∤ |C(y)|` (`Cent17D169.lean`): the Monster has elements `e` of orders `51`,
`68`, `119` (data leaves `Cent17E51/68/119.lean`); a power `y'` of `e` of order `17` commutes with a
power of order `3`, `4`, `7`.  Every `y` of order `17` generates a Sylow `17`-subgroup, so
`|C(y)| = |C(y')|`; hence `84 ∣ |C(y)|`, and the block theorem `no_13_17_block_84` excludes
`13 ∣ |C(y)|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)
open Subgroup

/-- `84 ∣ |C(y)|` for every `y` of order `17` of the Monster. -/
theorem cent17_dvd_84 (y : Gmat) (hy : orderOf y = 17) :
    84 ∣ Nat.card (centralizer ({y} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hM : ¬ 17 ^ 2 ∣ Nat.card Gmat := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [CFSG.Open.monsterOrder]
  have key : ∀ m : ℕ, 0 < m → (∃ e : Gmat, orderOf e = 17 * m) →
      m ∣ Nat.card (centralizer ({y} : Set Gmat)) := by
    rintro m hm ⟨e, he⟩
    obtain ⟨h1, h2⟩ := CFSG.LeanEval.Ore.GroupTheory.dvd_card_centralizer_pow (by omega) he
    rwa [CFSG.LeanEval.Ore.GroupTheory.card_centralizer_eq_of_orderOf_prime hM hy h1]
  have h3 := key 3 (by norm_num) exists_orderOf_51
  have h4 := key 4 (by norm_num) exists_orderOf_68
  have h7 := key 7 (by norm_num) exists_orderOf_119
  have h12 : 12 ∣ Nat.card (centralizer ({y} : Set Gmat)) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h4
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12 7) h12 h7

/-- the centraliser of an element of order 17 of the Monster has order prime to 13, by the block
theorem `no_13_17_block_84` (same conclusion as `cent17_not_dvd_13`, without `169 ∤ |C(y)|`). -/
theorem cent17_not_dvd_13_of_84 (y : Gmat) (hy : orderOf y = 17) :
    ¬ 13 ∣ Nat.card (centralizer ({y} : Set Gmat)) := by
  intro h13C
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hM : Nat.card Gmat = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71 := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [CFSG.Open.monsterOrder]
  obtain ⟨n, hn, h16n, hw⟩ := hasNormWordDvd_Gmat_17
  obtain ⟨g, k, hgk, hk⟩ := word_transfer (G := Gmat) (p := 17) (by norm_num) hw
    (by rw [hM]; norm_num) hy
  exact no_13_17_block_84 hM hy hgk (hk ▸ h16n) (cent17_primes y hy) (cent17_not_dvd_16 y hy)
    (cent17_not_dvd_9 y hy) (cent17_not_dvd_49 y hy) (cent17_dvd_84 y hy) h13C

end CFSG.LeanEval.Ore.M.BigPair
