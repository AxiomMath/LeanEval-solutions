module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P8_0 : wordLin (catR [u1W, zW]) = wordLin (catR [zW, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.1

theorem P8_1 : wordLin (catR [u1W, qW0]) = wordLin (catR [eW, qp0_2W, qp1_2W, qp2_4W, eW, eW, eW, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.1

theorem P8_2 : wordLin (catR [u1W, qW1]) = wordLin (catR [zp3W, qW0, qp1_3W, eW, qp3_3W, qp4_3W, eW, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.1

theorem P8_3 : wordLin (catR [u1W, qW2]) = wordLin (catR [zp3W, qp0_3W, qp1_2W, qp2_4W, qp3_2W, qW4, qp5_4W, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.1

theorem P8_4 : wordLin (catR [u1W, qW3]) = wordLin (catR [zp2W, qW0, qp1_3W, qW2, qp3_4W, qp4_4W, qp5_3W, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.1

theorem P8_5 : wordLin (catR [u1W, qW4]) = wordLin (catR [zp2W, qp0_4W, qp1_3W, qp2_2W, qp3_4W, qp4_4W, qp5_3W, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.1

theorem P8_6 : wordLin (catR [u1W, qW5]) = wordLin (catR [eW, qW0, qp1_2W, qp2_2W, eW, qp4_4W, qp5_4W, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.2.1

theorem P8_7 : wordLin (catR [u1W, u1W]) = wordLin (catR [u1p2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.2.2.1

theorem P8_8 : wordLin (catR [u1p2W, u1p2W]) = wordLin (catR [u1p4W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.2.2.2.1

theorem P8_9 : wordLin (catR [u1p4W, u1W]) = wordLin (catR []) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.2.2.2.2.1

theorem P8_10 : wordLin (catR [u2W, zW]) = wordLin (catR [zW, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.2.2.2.2.2.1

theorem P8_11 : wordLin (catR [u2W, qW0]) = wordLin (catR [zp4W, qp0_4W, qp1_2W, qp2_4W, qp3_3W, qp4_2W, qp5_4W, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd8.kd8_eq.2.2.2.2.2.2.2.2.2.2.2

theorem hzu1 : prodG [u1W, zW] = prodG [zW, u1W] :=
  eqL P8_0

theorem hactu1_0 : prodG [u1W, qW0] = prodG [eW, qp0_2W, qp1_2W, qp2_4W, eW, eW, eW, u1W] :=
  eqL P8_1

theorem hactu1_1 : prodG [u1W, qW1] = prodG [zp3W, qW0, qp1_3W, eW, qp3_3W, qp4_3W, eW, u1W] :=
  eqL P8_2

theorem hactu1_2 : prodG [u1W, qW2] = prodG [zp3W, qp0_3W, qp1_2W, qp2_4W, qp3_2W, qW4, qp5_4W, u1W] :=
  eqL P8_3

theorem hactu1_3 : prodG [u1W, qW3] = prodG [zp2W, qW0, qp1_3W, qW2, qp3_4W, qp4_4W, qp5_3W, u1W] :=
  eqL P8_4

theorem hactu1_4 : prodG [u1W, qW4] = prodG [zp2W, qp0_4W, qp1_3W, qp2_2W, qp3_4W, qp4_4W, qp5_3W, u1W] :=
  eqL P8_5

theorem hactu1_5 : prodG [u1W, qW5] = prodG [eW, qW0, qp1_2W, qp2_2W, eW, qp4_4W, qp5_4W, u1W] :=
  eqL P8_6

theorem hu1_2 : prodG [u1W, u1W] = prodG [u1p2W] :=
  eqL P8_7

theorem hu1_4 : prodG [u1p2W, u1p2W] = prodG [u1p4W] :=
  eqL P8_8

theorem hu1_5 : prodG [u1p4W, u1W] = prodG [] :=
  eqL P8_9

theorem hzu2 : prodG [u2W, zW] = prodG [zW, u2W] :=
  eqL P8_10

theorem hactu2_0 : prodG [u2W, qW0] = prodG [zp4W, qp0_4W, qp1_2W, qp2_4W, qp3_3W, qp4_2W, qp5_4W, u2W] :=
  eqL P8_11

end CFSG.LeanEval.Ore.M.C5B.Gmat
