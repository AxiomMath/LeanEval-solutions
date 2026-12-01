module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I62Id0
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Asm2p

/-!
# NonReal: elements of order 62

`nonreal_62`: every element of order 62 of `Gmat` that is not conjugate into `HmatG` is a commutator.  Route: the generic Sylow/`mem_of_data_2p` cover (prime `p = 31`, primitive root `r = 9`), fed with the verified word data (`w62_*`), using `31² ∤ |M|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I62

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

open CFSG.LeanEval.Ore.M

/-- Every element of order 62 of `Gmat` not conjugate into `HmatG` is a commutator. -/
theorem nonreal_62 : ∀ g : Gmat, orderOf g = 62 → (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
    g ∈ commutatorSet Gmat := by
  have hpM : ¬ 31 ^ 2 ∣ Nat.card Gmat := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [monsterOrder]
  have hgen : ∀ u, 0 < u → u < 31 → ∃ j, j < 31 ∧ (u ≡ (9 : ℕ) ^ j [MOD 31] ∨ u + (9 : ℕ) ^ j ≡ 0 [MOD 31]) := by
    have : ∀ u < 31, 0 < u → ∃ j < 31, (u ≡ (9 : ℕ) ^ j [MOD 31] ∨ u + (9 : ℕ) ^ j ≡ 0 [MOD 31]) := by decide
    exact fun u h0 h1 => this u h1 h0
  have := mem_of_data_2p (p := 31) (r := 9) (by norm_num) (by norm_num) hpM (gw w62_S) (gw w62_Y)
    (gw w62_N) (gw w62_Cs) (gw w62_G) (gw w62_Cgc) hCs hSY hY hY1 hSN hNY hgen mem_G hg0p hCg hg02
  simpa using this

end CFSG.LeanEval.Ore.M.NonReal.I62
