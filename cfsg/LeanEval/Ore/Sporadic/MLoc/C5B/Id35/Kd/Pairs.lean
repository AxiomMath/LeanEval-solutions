module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Words
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Kd

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_b ++ CFSG.LeanEval.Ore.M.C5B.Id35.c5_ai
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u1
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_b ++ CFSG.LeanEval.Ore.M.C5B.Id35.c5_u1
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2 ++ CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p2
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2 ++ CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p2
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p3
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p3 ++ CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p3
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p6
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2 ++ CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p6
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id35.c5_u2_p7

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5)]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Kd
