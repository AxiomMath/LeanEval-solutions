module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Chk
public import LeanEval.Ore.Sporadic.MLoc.Cg13.W13
public import LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.Main

/-!
# Word equalities for `CgLp 13`

The words `w13_Y, w13_A, w13_B, w13_E, …` over `Native.Gen` (generated data) and the word equalities
`P0, P1, …` between their `wordLin` images, taken from the kd-certificate `Cg13.Kd13`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Cg13.I13

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

theorem P0 : wordLin (w13_Y ++ w13_Y) = wordLin (w13_Y_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.1

theorem P1 : wordLin (w13_Y ++ w13_Y_p2) = wordLin (w13_Y_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.1

theorem P2 : wordLin (w13_Y_p3 ++ w13_Y_p3) = wordLin (w13_Y_p6) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.1

theorem P3 : wordLin (w13_Y_p6 ++ w13_Y_p6) = wordLin (w13_Y_p12) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.1

theorem P4 : wordLin (w13_Y ++ w13_Y_p12) = wordLin (w13_Y_p13) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.1

theorem P5 : wordLin (w13_Y) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.1

theorem P6 : wordLin (w13_A ++ w13_A) = wordLin (w13_A_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.1

theorem P7 : wordLin (w13_A ++ w13_A_p2) = wordLin (w13_A_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.1

theorem P8 : wordLin (w13_A_p2 ++ w13_A_p2) = wordLin (w13_A_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.1

theorem P9 : wordLin (w13_A_p4) = wordLin (tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.1

theorem P10 : wordLin (w13_B ++ w13_B) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P11 : wordLin (w13_A ++ w13_B) = wordLin (w13_B ++ w13_A_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.1

theorem P12 : wordLin (w13_A ++ w13_Y) = wordLin (w13_Y ++ w13_A) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P13 : wordLin (w13_B ++ w13_Y) = wordLin (w13_Y ++ w13_B) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P14 : wordLin (w13_E ++ w13_Y) = wordLin (w13_Y ++ w13_E) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P15 : wordLin (w13_E ++ w13_E) = wordLin (w13_E_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P16 : wordLin (w13_E ++ w13_E_p2) = wordLin (w13_E_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P17 : wordLin (w13_E) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P18 : wordLin (tStarW ++ w13_E) = wordLin (w13_E ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13.kd13_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CFSG.LeanEval.Ore.M.Cg13.I13
