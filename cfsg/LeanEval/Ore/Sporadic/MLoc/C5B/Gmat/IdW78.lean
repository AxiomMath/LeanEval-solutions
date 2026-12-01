module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WW78
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_1.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_2.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_3.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_4.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_1.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_2.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_3.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_4.Main

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

set_option maxRecDepth 100000

theorem hwA_7_1 : prodG [al7_1W, vppW] = prodG [vppW, al7_1W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_1.kdw_eq.1

theorem hwB_7_1 : prodG [be7_1W, vppW] = prodG [vppW, be7_1W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_1.kdw_eq.2.1

theorem hwC_7_1 : prodG [al7_1W, be7_1W] = prodG [zW, rep7W, be7_1W, al7_1W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_1.kdw_eq.2.2

theorem hwA_7_2 : prodG [al7_2W, vppW] = prodG [vppW, al7_2W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_2.kdw_eq.1

theorem hwB_7_2 : prodG [be7_2W, vppW] = prodG [vppW, be7_2W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_2.kdw_eq.2.1

theorem hwC_7_2 : prodG [al7_2W, be7_2W] = prodG [zp2W, rep7W, be7_2W, al7_2W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_2.kdw_eq.2.2

theorem hwA_7_3 : prodG [al7_3W, vppW] = prodG [vppW, al7_3W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_3.kdw_eq.1

theorem hwB_7_3 : prodG [be7_3W, vppW] = prodG [vppW, be7_3W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_3.kdw_eq.2.1

theorem hwC_7_3 : prodG [al7_3W, be7_3W] = prodG [zp3W, rep7W, be7_3W, al7_3W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_3.kdw_eq.2.2

theorem hwA_7_4 : prodG [al7_4W, vppW] = prodG [vppW, al7_4W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_4.kdw_eq.1

theorem hwB_7_4 : prodG [be7_4W, vppW] = prodG [vppW, be7_4W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_4.kdw_eq.2.1

theorem hwC_7_4 : prodG [al7_4W, be7_4W] = prodG [zp4W, rep7W, be7_4W, al7_4W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW7_4.kdw_eq.2.2

theorem hwA_8_1 : prodG [al8_1W, vppW] = prodG [vppW, al8_1W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_1.kdw_eq.1

theorem hwB_8_1 : prodG [be8_1W, vppW] = prodG [vppW, be8_1W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_1.kdw_eq.2.1

theorem hwC_8_1 : prodG [al8_1W, be8_1W] = prodG [zW, rep8W, be8_1W, al8_1W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_1.kdw_eq.2.2

theorem hwA_8_2 : prodG [al8_2W, vppW] = prodG [vppW, al8_2W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_2.kdw_eq.1

theorem hwB_8_2 : prodG [be8_2W, vppW] = prodG [vppW, be8_2W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_2.kdw_eq.2.1

theorem hwC_8_2 : prodG [al8_2W, be8_2W] = prodG [zp2W, rep8W, be8_2W, al8_2W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_2.kdw_eq.2.2

theorem hwA_8_3 : prodG [al8_3W, vppW] = prodG [vppW, al8_3W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_3.kdw_eq.1

theorem hwB_8_3 : prodG [be8_3W, vppW] = prodG [vppW, be8_3W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_3.kdw_eq.2.1

theorem hwC_8_3 : prodG [al8_3W, be8_3W] = prodG [zp3W, rep8W, be8_3W, al8_3W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_3.kdw_eq.2.2

theorem hwA_8_4 : prodG [al8_4W, vppW] = prodG [vppW, al8_4W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_4.kdw_eq.1

theorem hwB_8_4 : prodG [be8_4W, vppW] = prodG [vppW, be8_4W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_4.kdw_eq.2.1

theorem hwC_8_4 : prodG [al8_4W, be8_4W] = prodG [zp4W, rep8W, be8_4W, al8_4W] :=
  eqL CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdW8_4.kdw_eq.2.2

end CFSG.LeanEval.Ore.M.C5B.Gmat
