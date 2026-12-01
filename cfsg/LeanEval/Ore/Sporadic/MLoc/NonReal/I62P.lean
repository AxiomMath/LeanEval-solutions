module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Chk
public import LeanEval.Ore.Sporadic.MLoc.NonReal.W62
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.Main

/-!
# NonReal: word identities for order 62

The identities `P0, P1, …` (`wordLin (u ++ v) = wordLin w`) of the order-62 repeated-squaring chain, extracted from the kernel-dense check `Kd62.kd62_eq`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I62

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

theorem P0 : wordLin (w62_S ++ w62_Cs) = wordLin (w62_Cs ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.1

theorem P1 : wordLin (w62_Y ++ w62_S) = wordLin (w62_S ++ w62_Y) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.1

theorem P2 : wordLin (w62_Y ++ w62_Y) = wordLin (w62_Y_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.1

theorem P3 : wordLin (w62_Y_p2 ++ w62_Y_p2) = wordLin (w62_Y_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.1

theorem P4 : wordLin (w62_Y_p4 ++ w62_Y_p4) = wordLin (w62_Y_p8) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.1

theorem P5 : wordLin (w62_Y ++ w62_Y_p8) = wordLin (w62_Y_p9) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.1

theorem P6 : wordLin (w62_Y ++ w62_Y_p2) = wordLin (w62_Y_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.1

theorem P7 : wordLin (w62_Y_p3 ++ w62_Y_p3) = wordLin (w62_Y_p6) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.1

theorem P8 : wordLin (w62_Y ++ w62_Y_p6) = wordLin (w62_Y_p7) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.1

theorem P9 : wordLin (w62_Y_p7 ++ w62_Y_p7) = wordLin (w62_Y_p14) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.1

theorem P10 : wordLin (w62_Y ++ w62_Y_p14) = wordLin (w62_Y_p15) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P11 : wordLin (w62_Y_p15 ++ w62_Y_p15) = wordLin (w62_Y_p30) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.1

theorem P12 : wordLin (w62_Y ++ w62_Y_p30) = wordLin (w62_Y_p31) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P13 : wordLin (w62_Y) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P14 : wordLin (w62_N ++ w62_S) = wordLin (w62_S ++ w62_N) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P15 : wordLin (w62_Y ++ w62_N) = wordLin (w62_N ++ w62_Y_p9) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P16 : wordLin (w62_X ++ w62_Xi) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P17 : wordLin (w62_Yc ++ w62_Yci) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P18 : wordLin (w62_Yci ++ w62_Xi ++ w62_Yc ++ w62_X) = wordLin (w62_G) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P19 : wordLin (w62_G ++ w62_G) = wordLin (w62_G_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P20 : wordLin (w62_G ++ w62_G_p2) = wordLin (w62_G_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P21 : wordLin (w62_G_p3 ++ w62_G_p3) = wordLin (w62_G_p6) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P22 : wordLin (w62_G ++ w62_G_p6) = wordLin (w62_G_p7) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P23 : wordLin (w62_G_p7 ++ w62_G_p7) = wordLin (w62_G_p14) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P24 : wordLin (w62_G ++ w62_G_p14) = wordLin (w62_G_p15) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P25 : wordLin (w62_G_p15 ++ w62_G_p15) = wordLin (w62_G_p30) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P26 : wordLin (w62_G ++ w62_G_p30) = wordLin (w62_G_p31) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P27 : wordLin (w62_G_p31 ++ w62_G_p31) = wordLin (w62_G_p62) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P28 : wordLin (w62_G_p31 ++ w62_Cgc) = wordLin (w62_Cgc ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P29 : wordLin (w62_G_p2) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62.kd62_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CFSG.LeanEval.Ore.M.NonReal.I62
