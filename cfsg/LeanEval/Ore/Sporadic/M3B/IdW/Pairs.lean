module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.Words


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdW

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B

@[expose] def l0 : List Native.Gen := wN
@[expose] def r0 : List Native.Gen := wLong
@[expose] def l1 : List Native.Gen := tN ++ wN
@[expose] def r1 : List Native.Gen := wN ++ tN
@[expose] def l2 : List Native.Gen := wN ++ hwN
@[expose] def r2 : List Native.Gen := hwN ++ xN
@[expose] def l3 : List Native.Gen := tN ++ hwN
@[expose] def r3 : List Native.Gen := hwN ++ tpwN
@[expose] def l4 : List Native.Gen := tpwN ++ xN
@[expose] def r4 : List Native.Gen := xN ++ tpwN

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdW
