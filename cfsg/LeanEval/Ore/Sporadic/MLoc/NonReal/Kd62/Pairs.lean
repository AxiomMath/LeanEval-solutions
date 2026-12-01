module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.NonReal.W62
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_S ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Cs
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Cs ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_S
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_S ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p2
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p2 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p2
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p4
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p4 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p4
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p8
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p8
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p9
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p2
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p3
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p3 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p3
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p6
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p6
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p7
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p7 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p7
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p14
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p14
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p15
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p15 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p15
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p30
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p30
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p31
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y
@[expose] def r13 : List Native.Gen := []
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_N ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_S
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_S ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_N
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_N
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_N ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Y_p9
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_X ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Xi
@[expose] def r16 : List Native.Gen := []
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Yc ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Yci
@[expose] def r17 : List Native.Gen := []
@[expose] def l18 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Yci ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Xi ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Yc ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_X
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G
@[expose] def l19 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G
@[expose] def r19 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p2
@[expose] def l20 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p2
@[expose] def r20 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p3
@[expose] def l21 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p3 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p3
@[expose] def r21 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p6
@[expose] def l22 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p6
@[expose] def r22 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p7
@[expose] def l23 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p7 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p7
@[expose] def r23 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p14
@[expose] def l24 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p14
@[expose] def r24 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p15
@[expose] def l25 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p15 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p15
@[expose] def r25 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p30
@[expose] def l26 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p30
@[expose] def r26 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p31
@[expose] def l27 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p31 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p31
@[expose] def r27 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p62
@[expose] def l28 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p31 ++ CFSG.LeanEval.Ore.M.NonReal.I62.w62_Cgc
@[expose] def r28 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_Cgc ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l29 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I62.w62_G_p2
@[expose] def r29 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), ([], []), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), ([], [])] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), ([], []), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), ([], [])]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd62
