module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Chk
public import LeanEval.Ore.Sporadic.MLoc.NonReal.W104
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Main

/-!
# NonReal: word identities for order 104

The identities `P0, P1, …` (`wordLin (u ++ v) = wordLin w`) of the repeated-squaring chains of the order-104 generators, extracted from `Kd104.kd104_eq`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I104

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

theorem P0 : wordLin (w104_G0 ++ w104_G0) = wordLin (w104_G0_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.1

theorem P1 : wordLin (w104_G0_p2 ++ w104_G0_p2) = wordLin (w104_G0_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.1

theorem P2 : wordLin (w104_G0_p4 ++ w104_G0_p4) = wordLin (w104_G0_p8) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.1

theorem P3 : wordLin (w104_G0_p8 ++ w104_G0_p8) = wordLin (w104_G0_p16) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.1

theorem P4 : wordLin (w104_G0 ++ w104_G0_p16) = wordLin (w104_G0_p17) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.1

theorem P5 : wordLin (w104_G0_p17 ++ w104_G0_p17) = wordLin (w104_G0_p34) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.1

theorem P6 : wordLin (w104_G0 ++ w104_G0_p34) = wordLin (w104_G0_p35) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.1

theorem P7 : wordLin (w104_G0 ++ w104_G0_p4) = wordLin (w104_G0_p5) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.1

theorem P8 : wordLin (w104_G0_p5 ++ w104_G0_p5) = wordLin (w104_G0_p10) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.1

theorem P9 : wordLin (w104_G0_p10 ++ w104_G0_p10) = wordLin (w104_G0_p20) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.1

theorem P10 : wordLin (w104_G0_p20 ++ w104_G0_p20) = wordLin (w104_G0_p40) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P11 : wordLin (w104_G0 ++ w104_G0_p2) = wordLin (w104_G0_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.1

theorem P12 : wordLin (w104_G0_p3 ++ w104_G0_p3) = wordLin (w104_G0_p6) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P13 : wordLin (w104_G0_p6 ++ w104_G0_p6) = wordLin (w104_G0_p12) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P14 : wordLin (w104_G0 ++ w104_G0_p12) = wordLin (w104_G0_p13) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P15 : wordLin (w104_G0_p13 ++ w104_G0_p13) = wordLin (w104_G0_p26) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P16 : wordLin (w104_G0_p26 ++ w104_G0_p26) = wordLin (w104_G0_p52) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P17 : wordLin (w104_G0 ++ w104_G0_p6) = wordLin (w104_G0_p7) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P18 : wordLin (w104_G0_p7 ++ w104_G0_p7) = wordLin (w104_G0_p14) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P19 : wordLin (w104_G0 ++ w104_G0_p14) = wordLin (w104_G0_p15) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P20 : wordLin (w104_G0_p15 ++ w104_G0_p15) = wordLin (w104_G0_p30) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P21 : wordLin (w104_G0 ++ w104_G0_p30) = wordLin (w104_G0_p31) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P22 : wordLin (w104_G0_p31 ++ w104_G0_p31) = wordLin (w104_G0_p62) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P23 : wordLin (w104_G0 ++ w104_G0_p62) = wordLin (w104_G0_p63) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P24 : wordLin (w104_G0_p16 ++ w104_G0_p16) = wordLin (w104_G0_p32) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P25 : wordLin (w104_G0_p32 ++ w104_G0_p32) = wordLin (w104_G0_p64) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P26 : wordLin (w104_G0 ++ w104_G0_p64) = wordLin (w104_G0_p65) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P27 : wordLin (w104_G0 ++ w104_G0_p8) = wordLin (w104_G0_p9) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P28 : wordLin (w104_G0_p9 ++ w104_G0_p9) = wordLin (w104_G0_p18) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P29 : wordLin (w104_G0_p18 ++ w104_G0_p18) = wordLin (w104_G0_p36) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P30 : wordLin (w104_G0 ++ w104_G0_p36) = wordLin (w104_G0_p37) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P31 : wordLin (w104_G0_p37 ++ w104_G0_p37) = wordLin (w104_G0_p74) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P32 : wordLin (w104_G0 ++ w104_G0_p74) = wordLin (w104_G0_p75) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P33 : wordLin (w104_G0 ++ w104_G0_p10) = wordLin (w104_G0_p11) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P34 : wordLin (w104_G0_p11 ++ w104_G0_p11) = wordLin (w104_G0_p22) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P35 : wordLin (w104_G0_p22 ++ w104_G0_p22) = wordLin (w104_G0_p44) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P36 : wordLin (w104_G0 ++ w104_G0_p44) = wordLin (w104_G0_p45) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P37 : wordLin (w104_G0_p45 ++ w104_G0_p45) = wordLin (w104_G0_p90) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P38 : wordLin (w104_G0 ++ w104_G0_p90) = wordLin (w104_G0_p91) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P39 : wordLin (w104_G0_p52 ++ w104_G0_p52) = wordLin (w104_G0_p104) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P40 : wordLin (w104_G0_p52 ++ w104_Cs) = wordLin (w104_Cs ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P41 : wordLin (w104_G0_p8) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P42 : wordLin (w104_G0 ++ w104_N35) = wordLin (w104_N35 ++ w104_G0_p35) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P43 : wordLin (w104_G0 ++ w104_N75) = wordLin (w104_N75 ++ w104_G0_p75) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P44 : wordLin (w104_G0 ++ w104_N63) = wordLin (w104_N63 ++ w104_G0_p63) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P45 : wordLin (w104_W ++ w104_W) = wordLin (w104_W_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P46 : wordLin (w104_G0_p65 ++ w104_W) = wordLin (w104_W ++ w104_G0_p91) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P47 : wordLin (w104_G0_p40 ++ w104_W) = wordLin (w104_W ++ w104_G0_p40) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P48 : wordLin (w104_E3 ++ w104_E3) = wordLin (w104_E3_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P49 : wordLin (w104_E3 ++ w104_E3_p2) = wordLin (w104_E3_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P50 : wordLin (w104_E3) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P51 : wordLin (w104_G0_p52 ++ w104_E3) = wordLin (w104_E3 ++ w104_G0_p52) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P52 : wordLin (w104_G0_p40 ++ w104_E3) = wordLin (w104_E3 ++ w104_G0_p40) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P53 : wordLin (w104_X ++ w104_Xi) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P54 : wordLin (w104_Yc ++ w104_Yci) = wordLin ([]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P55 : wordLin (w104_Yci ++ w104_Xi ++ w104_Yc ++ w104_X) = wordLin (w104_G) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P56 : wordLin (w104_G ++ w104_G) = wordLin (w104_G_p2) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P57 : wordLin (w104_G_p2 ++ w104_G_p2) = wordLin (w104_G_p4) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P58 : wordLin (w104_G_p4 ++ w104_G_p4) = wordLin (w104_G_p8) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P59 : wordLin (w104_G ++ w104_G_p2) = wordLin (w104_G_p3) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P60 : wordLin (w104_G_p3 ++ w104_G_p3) = wordLin (w104_G_p6) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P61 : wordLin (w104_G_p6 ++ w104_G_p6) = wordLin (w104_G_p12) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P62 : wordLin (w104_G ++ w104_G_p12) = wordLin (w104_G_p13) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P63 : wordLin (w104_G_p13 ++ w104_G_p13) = wordLin (w104_G_p26) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P64 : wordLin (w104_G_p26 ++ w104_G_p26) = wordLin (w104_G_p52) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P65 : wordLin (w104_G_p52 ++ w104_G_p52) = wordLin (w104_G_p104) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P66 : wordLin (w104_G_p52 ++ w104_Cgc) = wordLin (w104_Cgc ++ tStarW) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem P67 : wordLin (w104_G_p8) ≠ wordLin [] :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.kd104_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CFSG.LeanEval.Ore.M.NonReal.I104
