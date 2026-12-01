module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WW
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR1

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6W, CFSG.LeanEval.Ore.M.C5B.Gmat.e6W]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p2W]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e6p2W]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p4W]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e6p4W]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p8W]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e6p8W]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p16W]
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e6p8W]
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p24W]
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e6p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e6W]
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep6W]
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW]
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7W]
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7W, CFSG.LeanEval.Ore.M.C5B.Gmat.e7W]
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p2W]
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e7p2W]
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p4W]
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e7p4W]
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p8W]
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e7p8W]
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p16W]
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e7p8W]
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p24W]
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e7p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e7W]
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep7W]
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW]
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8W]
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e8W]
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p2W]
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e8p2W]
@[expose] def r16 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p4W]
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e8p4W]
@[expose] def r17 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p8W]
@[expose] def l18 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e8p8W]
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p16W]
@[expose] def l19 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e8p8W]
@[expose] def r19 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p24W]
@[expose] def l20 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e8p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e8W]
@[expose] def r20 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep8W]
@[expose] def l21 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW]
@[expose] def r21 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9W]
@[expose] def l22 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9W, CFSG.LeanEval.Ore.M.C5B.Gmat.e9W]
@[expose] def r22 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p2W]
@[expose] def l23 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e9p2W]
@[expose] def r23 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p4W]
@[expose] def l24 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e9p4W]
@[expose] def r24 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p8W]
@[expose] def l25 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e9p8W]
@[expose] def r25 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p16W]
@[expose] def l26 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e9p8W]
@[expose] def r26 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p24W]
@[expose] def l27 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e9p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e9W]
@[expose] def r27 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep9W]
@[expose] def l28 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.biW]
@[expose] def r28 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR1
