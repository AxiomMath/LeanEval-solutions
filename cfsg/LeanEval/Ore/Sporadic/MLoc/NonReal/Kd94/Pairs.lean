module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.NonReal.W94
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_S ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Cs
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Cs ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_S
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_S ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p2
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p2 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p2
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p4
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p4
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p5
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p5 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p5
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p10
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p10 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p10
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p20
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p20
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p21
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p10
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p11
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p11 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p11
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p22
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p22
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p23
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p23 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p23
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p46
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p46
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p47
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y
@[expose] def r13 : List Native.Gen := []
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_N ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_S
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_S ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_N
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_N
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_N ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Y_p21
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_X ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Xi
@[expose] def r16 : List Native.Gen := []
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Yc ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Yci
@[expose] def r17 : List Native.Gen := []
@[expose] def l18 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Yci ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Xi ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Yc ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_X
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G
@[expose] def l19 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G
@[expose] def r19 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p2
@[expose] def l20 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p2 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p2
@[expose] def r20 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p4
@[expose] def l21 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p4
@[expose] def r21 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p5
@[expose] def l22 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p5 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p5
@[expose] def r22 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p10
@[expose] def l23 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p10
@[expose] def r23 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p11
@[expose] def l24 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p11 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p11
@[expose] def r24 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p22
@[expose] def l25 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p22
@[expose] def r25 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p23
@[expose] def l26 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p23 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p23
@[expose] def r26 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p46
@[expose] def l27 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p46
@[expose] def r27 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p47
@[expose] def l28 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p47 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p47
@[expose] def r28 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p94
@[expose] def l29 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p47 ++ CFSG.LeanEval.Ore.M.NonReal.I94.w94_Cgc
@[expose] def r29 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_Cgc ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l30 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I94.w94_G_p2
@[expose] def r30 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29), ([], [])] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), ([], []), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29), (l30, r30)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), ([], []), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29), ([], [])]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd94
