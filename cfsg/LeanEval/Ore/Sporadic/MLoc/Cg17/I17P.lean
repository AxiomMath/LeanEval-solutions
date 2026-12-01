module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Chk
public import LeanEval.Ore.Sporadic.MLoc.Cg17.W17
public import LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.Main

/-!
# Word equalities for `CgLp 17`

The words `w17_Y, w17_R, w17_S, …` over `Native.Gen` (generated data) and the word equalities
`P0, P1, …` between their `wordLin` images, taken from the kd-certificate `Cg17.Kd17`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Cg17.I17

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

theorem P0 : wordLin (w17_Y ++ w17_Y) = wordLin (w17_Y_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.1

theorem P1 : wordLin (w17_Y_p2 ++ w17_Y_p2) = wordLin (w17_Y_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.1

theorem P2 : wordLin (w17_Y_p4 ++ w17_Y_p4) = wordLin (w17_Y_p8) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.1

theorem P3 : wordLin (w17_Y_p8 ++ w17_Y_p8) = wordLin (w17_Y_p16) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.1

theorem P4 : wordLin (w17_Y ++ w17_Y_p16) = wordLin (w17_Y_p17) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.1

theorem P5 : wordLin (w17_Y) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.1

theorem P6 : wordLin (w17_R ++ w17_R) = wordLin (tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.2.1

theorem P7 : wordLin (tStarW ++ w17_R) = wordLin (w17_R3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.2.2.1

theorem P8 : wordLin (w17_S ++ w17_S) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.2.2.2.1

theorem P9 : wordLin (w17_R ++ w17_Y) = wordLin (w17_Y ++ w17_R) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.2.2.2.2.1

theorem P10 : wordLin (w17_S ++ w17_Y) = wordLin (w17_Y ++ w17_S) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P11 : wordLin (w17_R ++ w17_S) = wordLin (w17_S ++ w17_R3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.kd17_eq.2.2.2.2.2.2.2.2.2.2.2

end CFSG.LeanEval.Ore.M.Cg17.I17
