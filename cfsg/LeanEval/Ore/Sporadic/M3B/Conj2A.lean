module

public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.Id2A.Main
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterKleinThree
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

/-!
# M3B: `uH0` is a 2A involution (`h2A`)

`ConjW`: `uH0 = wH0 * zH0 = gw uN` with `uN = zN ++ wN`.  `Id2A` (`kd_run`, kernel-checked) gives an 82-letter
native word `gW` with `wordLin (uN ++ gW) = wordLin (gW ++ tStarW)`, `tStarW = [ρ(false,0,191)]`, whose `gw` is
`tGmat`.  Hence `uH0` is conjugate to `tGmat`, so `|C(uH0)| = |C(tGmat)| = 2 * |B|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Id2A

/-- the conjugating word -/
@[expose] def gW2A : List Native.Gen := gW

theorem l0_eq_2A : l0 = uN ++ gW2A := rfl

theorem r0_eq_2A : r0 = gW2A ++ tStarW := rfl

theorem gw_uN_2A : gw uN = uH0 := by
  show gw (zN ++ wN) = wH0 * zH0
  rw [gw_append]; rfl

theorem uH0_conj_tGmat : ∃ c : Gmat, c * uH0 * c⁻¹ = tGmat := by
  have h := id2a_eq
  have e : (pp.getD 0 ([], [])) = (l0, r0) := rfl
  rw [e] at h
  have h' : gw l0 = gw r0 := Subtype.ext h
  rw [l0_eq_2A, r0_eq_2A, gw_append, gw_append, gw_uN_2A, gw_tStarW] at h'
  refine ⟨gw gW2A, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact h'

/-- **`h2A`**: `uH0` is a `2A` involution, `|C(uH0)| = 2 * |B|`. -/
theorem h2A_uH0 : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder := by
  obtain ⟨c, hc⟩ := uH0_conj_tGmat
  rw [← natCard_centralizer_conj' c uH0, hc, natCard_centralizer_tGmat]

end CFSG.LeanEval.Ore.M3B
