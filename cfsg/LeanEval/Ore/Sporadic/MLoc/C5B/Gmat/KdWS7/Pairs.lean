module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WW
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWS7

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_2W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be9_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_2W]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_2W]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep9W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_2W]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_3W]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be9_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_3W]
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_3W]
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp3W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep9W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_3W]
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_4W]
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be9_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_4W]
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_4W]
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp4W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep9W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_4W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWS7
