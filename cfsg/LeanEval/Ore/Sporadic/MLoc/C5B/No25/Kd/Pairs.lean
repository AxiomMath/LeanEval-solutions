module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.No25.Words
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD2

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.aW
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c1n
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.aW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW ++ CFSG.LeanEval.Ore.M.C5B.Gmat.bW
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c2n
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c1n ++ CFSG.LeanEval.Ore.M.C5B.No25.c1n
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.p2_1
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.p2_1 ++ CFSG.LeanEval.Ore.M.C5B.No25.p2_1
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.p4_1
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c1n ++ CFSG.LeanEval.Ore.M.C5B.No25.p4_1
@[expose] def r4 : List Native.Gen := []
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c2n ++ CFSG.LeanEval.Ore.M.C5B.No25.c2n
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.p2_2
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.p2_2 ++ CFSG.LeanEval.Ore.M.C5B.No25.p2_2
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.p4_2
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c2n ++ CFSG.LeanEval.Ore.M.C5B.No25.p4_2
@[expose] def r7 : List Native.Gen := []
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c2n ++ CFSG.LeanEval.Ore.M.C5B.No25.c1n
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.No25.c1n ++ CFSG.LeanEval.Ore.M.C5B.No25.c2n

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd
