module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd1

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW4, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_2W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_3W]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_2W]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_4W]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp4_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW5, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_2W]
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5]
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_3W]
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_2W]
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_4W]
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qp5_4W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5]
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW]
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp3W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2]
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3]
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4]
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5]
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2]
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp4W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3]
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4]
@[expose] def r16 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW4, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5]
@[expose] def r17 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zp2W, CFSG.LeanEval.Ore.M.C5B.Gmat.qW5, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def l18 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW2, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0]
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW0, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2]
@[expose] def l19 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW2, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1]
@[expose] def r19 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.zW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW1, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2]
@[expose] def l20 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.qW2, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3]
@[expose] def r20 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.eW, CFSG.LeanEval.Ore.M.C5B.Gmat.qW3, CFSG.LeanEval.Ore.M.C5B.Gmat.qW2]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd1
