module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P3_0 : wordLin (catR [aiW, aW]) = wordLin (catR []) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.1

theorem P3_1 : wordLin (catR [bW, biW]) = wordLin (catR []) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.1

theorem P3_2 : wordLin (catR [biW, bW]) = wordLin (catR []) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.1

theorem P3_3 : wordLin (catR [aW, zW]) = wordLin (catR [zW, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.1

theorem P3_4 : wordLin (catR [bW, zW]) = wordLin (catR [zW, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.1

theorem P3_5 : wordLin (catR [aW, qW0]) = wordLin (catR [zp3W, qp0_4W, qW1, qp2_3W, qW3, qW4, qp5_2W, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.1

theorem P3_6 : wordLin (catR [aW, qW1]) = wordLin (catR [zp4W, qp0_4W, eW, qW2, eW, eW, qW5, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.2.1

theorem P3_7 : wordLin (catR [aW, qW2]) = wordLin (catR [zp4W, qW0, qW1, eW, qp3_4W, qp4_4W, qp5_3W, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.2.2.1

theorem P3_8 : wordLin (catR [aW, qW3]) = wordLin (catR [zp2W, qp0_3W, qW1, qp2_4W, eW, qp4_4W, qp5_4W, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.2.2.2.1

theorem P3_9 : wordLin (catR [aW, qW4]) = wordLin (catR [zp3W, eW, qp1_2W, qp2_4W, qp3_3W, qp4_4W, qp5_4W, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.2.2.2.2.1

theorem P3_10 : wordLin (catR [aW, qW5]) = wordLin (catR [eW, qp0_2W, qW1, qW2, qp3_2W, qp4_4W, eW, aW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P3_11 : wordLin (catR [bW, qW0]) = wordLin (catR [eW, qW0, qp1_3W, qp2_4W, qW3, qp4_3W, qp5_3W, bW]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd3.kd3_eq.2.2.2.2.2.2.2.2.2.2.2

theorem hia : prodG [aiW, aW] = prodG [] :=
  eqL P3_0

theorem hbi : prodG [bW, biW] = prodG [] :=
  eqL P3_1

theorem hib : prodG [biW, bW] = prodG [] :=
  eqL P3_2

theorem hza : prodG [aW, zW] = prodG [zW, aW] :=
  eqL P3_3

theorem hzb : prodG [bW, zW] = prodG [zW, bW] :=
  eqL P3_4

theorem hacta_0 : prodG [aW, qW0] = prodG [zp3W, qp0_4W, qW1, qp2_3W, qW3, qW4, qp5_2W, aW] :=
  eqL P3_5

theorem hacta_1 : prodG [aW, qW1] = prodG [zp4W, qp0_4W, eW, qW2, eW, eW, qW5, aW] :=
  eqL P3_6

theorem hacta_2 : prodG [aW, qW2] = prodG [zp4W, qW0, qW1, eW, qp3_4W, qp4_4W, qp5_3W, aW] :=
  eqL P3_7

theorem hacta_3 : prodG [aW, qW3] = prodG [zp2W, qp0_3W, qW1, qp2_4W, eW, qp4_4W, qp5_4W, aW] :=
  eqL P3_8

theorem hacta_4 : prodG [aW, qW4] = prodG [zp3W, eW, qp1_2W, qp2_4W, qp3_3W, qp4_4W, qp5_4W, aW] :=
  eqL P3_9

theorem hacta_5 : prodG [aW, qW5] = prodG [eW, qp0_2W, qW1, qW2, qp3_2W, qp4_4W, eW, aW] :=
  eqL P3_10

theorem hactb_0 : prodG [bW, qW0] = prodG [eW, qW0, qp1_3W, qp2_4W, qW3, qp4_3W, qp5_3W, bW] :=
  eqL P3_11

end CFSG.LeanEval.Ore.M.C5B.Gmat
