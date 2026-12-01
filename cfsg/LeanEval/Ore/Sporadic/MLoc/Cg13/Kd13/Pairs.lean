module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.Cg13.W13
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p2
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p2
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p3
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p3 ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p3
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p6
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p6 ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p6
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p12
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p12
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y_p13
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y
@[expose] def r5 : List Native.Gen := []
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_A
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p2
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p2
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p3
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p2 ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p2
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p4
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p4
@[expose] def r9 : List Native.Gen := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_B ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_B
@[expose] def r10 : List Native.Gen := []
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_B
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_B ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_A_p3
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_A ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_A
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_B ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_B
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_Y ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_E
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_E
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E_p2
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_E_p2
@[expose] def r16 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E_p3
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E
@[expose] def r17 : List Native.Gen := []
@[expose] def l18 : List Native.Gen := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW ++ CFSG.LeanEval.Ore.M.Cg13.I13.w13_E
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg13.I13.w13_E ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), ([], []), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), ([], []), (l18, r18)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), ([], []), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), ([], []), (l18, r18)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg13.Kd13
