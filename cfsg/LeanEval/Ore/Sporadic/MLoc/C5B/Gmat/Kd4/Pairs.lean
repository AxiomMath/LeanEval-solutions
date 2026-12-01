module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp0_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qp2_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3, CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp3W, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qp1_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp2_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp3_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zW, CFSG.LeanEval.Ore.M.C5B.Gmat.qp0_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp1_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp2_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp3_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp0_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp1_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qp3_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd4
