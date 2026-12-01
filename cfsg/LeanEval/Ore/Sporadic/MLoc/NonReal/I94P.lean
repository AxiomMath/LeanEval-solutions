module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Chk
public import LeanEval.Ore.Sporadic.MLoc.NonReal.W94
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.Main

/-!
# NonReal: word identities for order 94

The identities `P0, P1, …` (`wordLin (u ++ v) = wordLin w`) of the order-94 repeated-squaring chain, extracted from the kernel-dense check `Kd94.kd94_eq`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I94

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

theorem P0 : wordLin (w94_S ++ w94_Cs) = wordLin (w94_Cs ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.1

theorem P1 : wordLin (w94_Y ++ w94_S) = wordLin (w94_S ++ w94_Y) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.1

theorem P2 : wordLin (w94_Y ++ w94_Y) = wordLin (w94_Y_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.1

theorem P3 : wordLin (w94_Y_p2 ++ w94_Y_p2) = wordLin (w94_Y_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.1

theorem P4 : wordLin (w94_Y ++ w94_Y_p4) = wordLin (w94_Y_p5) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.1

theorem P5 : wordLin (w94_Y_p5 ++ w94_Y_p5) = wordLin (w94_Y_p10) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.1

theorem P6 : wordLin (w94_Y_p10 ++ w94_Y_p10) = wordLin (w94_Y_p20) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.1

theorem P7 : wordLin (w94_Y ++ w94_Y_p20) = wordLin (w94_Y_p21) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.1

theorem P8 : wordLin (w94_Y ++ w94_Y_p10) = wordLin (w94_Y_p11) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.1

theorem P9 : wordLin (w94_Y_p11 ++ w94_Y_p11) = wordLin (w94_Y_p22) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.1

theorem P10 : wordLin (w94_Y ++ w94_Y_p22) = wordLin (w94_Y_p23) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P11 : wordLin (w94_Y_p23 ++ w94_Y_p23) = wordLin (w94_Y_p46) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.1

theorem P12 : wordLin (w94_Y ++ w94_Y_p46) = wordLin (w94_Y_p47) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P13 : wordLin (w94_Y) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P14 : wordLin (w94_N ++ w94_S) = wordLin (w94_S ++ w94_N) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P15 : wordLin (w94_Y ++ w94_N) = wordLin (w94_N ++ w94_Y_p21) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P16 : wordLin (w94_X ++ w94_Xi) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P17 : wordLin (w94_Yc ++ w94_Yci) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P18 : wordLin (w94_Yci ++ w94_Xi ++ w94_Yc ++ w94_X) = wordLin (w94_G) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P19 : wordLin (w94_G ++ w94_G) = wordLin (w94_G_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P20 : wordLin (w94_G_p2 ++ w94_G_p2) = wordLin (w94_G_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P21 : wordLin (w94_G ++ w94_G_p4) = wordLin (w94_G_p5) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P22 : wordLin (w94_G_p5 ++ w94_G_p5) = wordLin (w94_G_p10) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P23 : wordLin (w94_G ++ w94_G_p10) = wordLin (w94_G_p11) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P24 : wordLin (w94_G_p11 ++ w94_G_p11) = wordLin (w94_G_p22) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P25 : wordLin (w94_G ++ w94_G_p22) = wordLin (w94_G_p23) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P26 : wordLin (w94_G_p23 ++ w94_G_p23) = wordLin (w94_G_p46) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P27 : wordLin (w94_G ++ w94_G_p46) = wordLin (w94_G_p47) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P28 : wordLin (w94_G_p47 ++ w94_G_p47) = wordLin (w94_G_p94) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P29 : wordLin (w94_G_p47 ++ w94_Cgc) = wordLin (w94_Cgc ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P30 : wordLin (w94_G_p2) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94.kd94_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CFSG.LeanEval.Ore.M.NonReal.I94
