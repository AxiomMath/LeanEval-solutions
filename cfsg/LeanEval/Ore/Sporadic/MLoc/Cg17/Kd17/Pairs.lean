module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.Cg17.W17
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p2
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p2 ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p2
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p4
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p4 ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p4
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p8
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p8 ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p8
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p16
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p16
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y_p17
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y
@[expose] def r5 : List Native.Gen := []
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_R ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_R
@[expose] def r6 : List Native.Gen := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l7 : List Native.Gen := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_R
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_R3
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_S ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_S
@[expose] def r8 : List Native.Gen := []
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_R ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_R
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_S ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_Y ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_S
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_R ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_S
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.Cg17.I17.w17_S ++ CFSG.LeanEval.Ore.M.Cg17.I17.w17_R3

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), ([], []), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), ([], []), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17
