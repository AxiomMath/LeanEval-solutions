module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.Words
public import LeanEval.Ore.Sporadic.M3B.Words2


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdZ

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443

@[expose] def l0 : List Native.Gen := zN
@[expose] def r0 : List Native.Gen := powL 33 b2N ++ qWordOf zV 2
@[expose] def l1 : List Native.Gen := tN ++ zN
@[expose] def r1 : List Native.Gen := zN ++ tN
@[expose] def l2 : List Native.Gen := zN ++ hzN
@[expose] def r2 : List Native.Gen := hzN ++ xN
@[expose] def l3 : List Native.Gen := tN ++ hzN
@[expose] def r3 : List Native.Gen := hzN ++ tpzN
@[expose] def l4 : List Native.Gen := tpzN ++ xN
@[expose] def r4 : List Native.Gen := xN ++ tpzN

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdZ
