module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WW
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWS6

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al5_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.be5_4W]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp4W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep5W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be5_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.al5_4W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_1W]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be6_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_1W]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_1W]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zW, CFSG.LeanEval.Ore.M.C5B.Gmat.rep6W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_1W]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_2W]
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be6_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_2W]
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_2W]
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep6W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_2W]
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_3W]
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be6_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_3W]
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_3W]
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp3W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep6W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_3W, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_3W]
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_4W]
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be6_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_4W]
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al6_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_4W]
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp4W, CFSG.LeanEval.Ore.M.C5B.Gmat.rep6W, CFSG.LeanEval.Ore.M.C5B.Gmat.be6_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.al6_4W]
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_1W]
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.be9_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.vppW]
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.vppW, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_1W]
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.al9_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_1W]
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zW, CFSG.LeanEval.Ore.M.C5B.Gmat.rep9W, CFSG.LeanEval.Ore.M.C5B.Gmat.be9_1W, CFSG.LeanEval.Ore.M.C5B.Gmat.al9_1W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWS6
