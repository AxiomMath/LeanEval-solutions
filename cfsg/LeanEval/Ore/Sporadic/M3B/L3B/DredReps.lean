module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredAsm2

/-!
# The fixed words of the `Dred` leaf: `RepsOk`
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

theorem repsOk : RepsOk := by
  have h1 : letterOk wY1 := by unfold letterOk; decide +kernel
  have h2 : letterOk wD4 := by unfold letterOk; decide +kernel
  refine ⟨h1, h2, by decide +kernel, ?_⟩
  intro i hi
  have hy : cMat ((y1 : GLt) : Mat) = Wc wY1 := cMat_Wg _ h1
  have hd : cMat ((Wg wD4 : GLt) : Mat) = Wc wD4 := cMat_Wg _ h2
  unfold cRep repD
  split_ifs <;> simp [hy, hd]

end CFSG.LeanEval.Ore.M
