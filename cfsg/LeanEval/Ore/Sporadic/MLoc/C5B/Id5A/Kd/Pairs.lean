module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id5A.Words
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id5A.Kd

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5ai
@[expose] def r0 : List Native.Gen := []
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_d
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_d ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5ai
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_d ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_cd
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_cd ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a_p2
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a_p2 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a_p2
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a_p4
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a_p4
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a_p5
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a
@[expose] def r6 : List Native.Gen := []
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p2
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p2 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p2
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p4
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p4
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p5
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p5 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p5
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p10
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p10
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11_p11
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11
@[expose] def r12 : List Native.Gen := []
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id5A.c5_y11 ++ CFSG.LeanEval.Ore.M.C5B.Id5A.c5_x5a

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), ([], []), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), ([], []), (l13, r13)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), ([], []), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), ([], []), (l13, r13)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id5A.Kd
