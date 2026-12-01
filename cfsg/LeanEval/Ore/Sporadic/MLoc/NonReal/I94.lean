module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I94Id0
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Asm2p

/-!
# NonReal: elements of order 94

`nonreal_94`: every element of order 94 of `Gmat` that is not conjugate into `HmatG` is a commutator.  Same route as order 62, with prime `p = 47` and the word data `w94_*`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I94

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

open CFSG.LeanEval.Ore.M

/-- Every element of order 94 of `Gmat` not conjugate into `HmatG` is a commutator. -/
theorem nonreal_94 : ∀ g : Gmat, orderOf g = 94 → (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
    g ∈ commutatorSet Gmat := by
  have hpM : ¬ 47 ^ 2 ∣ Nat.card Gmat := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [monsterOrder]
  have hgen : ∀ u, 0 < u → u < 47 → ∃ j, j < 47 ∧ (u ≡ (21 : ℕ) ^ j [MOD 47] ∨ u + (21 : ℕ) ^ j ≡ 0 [MOD 47]) := by
    have : ∀ u < 47, 0 < u → ∃ j < 47, (u ≡ (21 : ℕ) ^ j [MOD 47] ∨ u + (21 : ℕ) ^ j ≡ 0 [MOD 47]) := by decide
    exact fun u h0 h1 => this u h1 h0
  have := mem_of_data_2p (p := 47) (r := 21) (by norm_num) (by norm_num) hpM (gw w94_S) (gw w94_Y)
    (gw w94_N) (gw w94_Cs) (gw w94_G) (gw w94_Cgc) hCs hSY hY hY1 hSN hNY hgen mem_G hg0p hCg hg02
  simpa using this

end CFSG.LeanEval.Ore.M.NonReal.I94
