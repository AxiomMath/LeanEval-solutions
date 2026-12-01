module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P4_0 : wordLin (catR [bW, qW1]) = wordLin (catR [zp2W, qp0_3W, eW, qW2, eW, qp4_3W, qW5, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4.kd4_eq.1

theorem P4_1 : wordLin (catR [bW, qW2]) = wordLin (catR [zp2W, qW0, eW, qp2_3W, qW3, qp4_3W, qp5_2W, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4.kd4_eq.2.1

theorem P4_2 : wordLin (catR [bW, qW3]) = wordLin (catR [zp3W, eW, qp1_2W, qp2_2W, qp3_2W, eW, qW5, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4.kd4_eq.2.2.1

theorem P4_3 : wordLin (catR [bW, qW4]) = wordLin (catR [zW, qp0_3W, qp1_3W, qp2_4W, qp3_2W, qp4_4W, qp5_4W, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4.kd4_eq.2.2.2.1

theorem P4_4 : wordLin (catR [bW, qW5]) = wordLin (catR [zp2W, qp0_3W, qp1_3W, eW, qp3_2W, qp4_2W, eW, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4.kd4_eq.2.2.2.2

theorem hactb_1 : prodG [bW, qW1] = prodG [zp2W, qp0_3W, eW, qW2, eW, qp4_3W, qW5, bW] :=
  eqL P4_0

theorem hactb_2 : prodG [bW, qW2] = prodG [zp2W, qW0, eW, qp2_3W, qW3, qp4_3W, qp5_2W, bW] :=
  eqL P4_1

theorem hactb_3 : prodG [bW, qW3] = prodG [zp3W, eW, qp1_2W, qp2_2W, qp3_2W, eW, qW5, bW] :=
  eqL P4_2

theorem hactb_4 : prodG [bW, qW4] = prodG [zW, qp0_3W, qp1_3W, qp2_4W, qp3_2W, qp4_4W, qp5_4W, bW] :=
  eqL P4_3

theorem hactb_5 : prodG [bW, qW5] = prodG [zp2W, qp0_3W, qp1_3W, eW, qp3_2W, qp4_2W, eW, bW] :=
  eqL P4_4

end CFSG.LeanEval.Ore.M.C5B.Gmat
