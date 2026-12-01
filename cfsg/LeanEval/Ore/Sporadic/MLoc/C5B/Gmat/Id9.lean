module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem P9_0 : wordLin (catR [u2W, qW1]) = wordLin (catR [zp3W, qW0, qp1_2W, qp2_4W, eW, qp4_3W, eW, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.1

theorem P9_1 : wordLin (catR [u2W, qW2]) = wordLin (catR [zp4W, qp0_3W, qp1_3W, qp2_4W, qp3_2W, qp4_4W, qW5, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.1

theorem P9_2 : wordLin (catR [u2W, qW3]) = wordLin (catR [zp3W, eW, qp1_3W, eW, qp3_3W, qp4_2W, qp5_3W, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.1

theorem P9_3 : wordLin (catR [u2W, qW4]) = wordLin (catR [zp3W, qp0_2W, qW1, eW, qp3_3W, eW, qp5_4W, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.2.1

theorem P9_4 : wordLin (catR [u2W, qW5]) = wordLin (catR [eW, qp0_3W, qW1, qW2, eW, qW4, qp5_3W, u2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.2.2.1

theorem P9_5 : wordLin (catR [u2W, u2W]) = wordLin (catR [u2p2W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.2.2.2.1

theorem P9_6 : wordLin (catR [u2p2W, u2p2W]) = wordLin (catR [u2p4W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.2.2.2.2.1

theorem P9_7 : wordLin (catR [u2p4W, u2W]) = wordLin (catR []) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.2.2.2.2.2.1

theorem P9_8 : wordLin (catR [u1W, u2W]) = wordLin (catR [u2W, u1W]) :=
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd9.kd9_eq.2.2.2.2.2.2.2.2

theorem hactu2_1 : prodG [u2W, qW1] = prodG [zp3W, qW0, qp1_2W, qp2_4W, eW, qp4_3W, eW, u2W] :=
  eqL P9_0

theorem hactu2_2 : prodG [u2W, qW2] = prodG [zp4W, qp0_3W, qp1_3W, qp2_4W, qp3_2W, qp4_4W, qW5, u2W] :=
  eqL P9_1

theorem hactu2_3 : prodG [u2W, qW3] = prodG [zp3W, eW, qp1_3W, eW, qp3_3W, qp4_2W, qp5_3W, u2W] :=
  eqL P9_2

theorem hactu2_4 : prodG [u2W, qW4] = prodG [zp3W, qp0_2W, qW1, eW, qp3_3W, eW, qp5_4W, u2W] :=
  eqL P9_3

theorem hactu2_5 : prodG [u2W, qW5] = prodG [eW, qp0_3W, qW1, qW2, eW, qW4, qp5_3W, u2W] :=
  eqL P9_4

theorem hu2_2 : prodG [u2W, u2W] = prodG [u2p2W] :=
  eqL P9_5

theorem hu2_4 : prodG [u2p2W, u2p2W] = prodG [u2p4W] :=
  eqL P9_6

theorem hu2_5 : prodG [u2p4W, u2W] = prodG [] :=
  eqL P9_7

theorem hu12 : prodG [u1W, u2W] = prodG [u2W, u1W] :=
  eqL P9_8

end CFSG.LeanEval.Ore.M.C5B.Gmat
