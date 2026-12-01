module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WW
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR2

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10W, CFSG.LeanEval.Ore.M.C5B.Gmat.e10W]
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p2W]
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e10p2W]
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p4W]
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e10p4W]
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p8W]
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e10p8W]
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p16W]
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e10p8W]
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p24W]
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e10p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e10W]
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep10W]
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.biW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW]
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11W]
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11W, CFSG.LeanEval.Ore.M.C5B.Gmat.e11W]
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p2W]
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e11p2W]
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p4W]
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e11p4W]
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p8W]
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e11p8W]
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p16W]
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e11p8W]
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p24W]
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e11p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e11W]
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep11W]
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aiW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW, CFSG.LeanEval.Ore.M.C5B.Gmat.aW, CFSG.LeanEval.Ore.M.C5B.Gmat.bW]
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12W]
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12W, CFSG.LeanEval.Ore.M.C5B.Gmat.e12W]
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p2W]
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p2W, CFSG.LeanEval.Ore.M.C5B.Gmat.e12p2W]
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p4W]
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p4W, CFSG.LeanEval.Ore.M.C5B.Gmat.e12p4W]
@[expose] def r16 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p8W]
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p8W, CFSG.LeanEval.Ore.M.C5B.Gmat.e12p8W]
@[expose] def r17 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p16W]
@[expose] def l18 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p16W, CFSG.LeanEval.Ore.M.C5B.Gmat.e12p8W]
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p24W]
@[expose] def l19 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.e12p24W, CFSG.LeanEval.Ore.M.C5B.Gmat.e12W]
@[expose] def r19 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.catR [CFSG.LeanEval.Ore.M.C5B.Gmat.rep12W]

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR2
