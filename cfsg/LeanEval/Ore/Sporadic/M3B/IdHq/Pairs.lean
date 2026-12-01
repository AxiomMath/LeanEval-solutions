module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.Words2


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443

@[expose] def l0 : List Native.Gen := zN ++ hW_b2
@[expose] def r0 : List Native.Gen := hW_b2 ++ zN ++ Q_b2
@[expose] def l1 : List Native.Gen := zN ++ hW_b1sq
@[expose] def r1 : List Native.Gen := hW_b1sq ++ zN ++ Q_b1sq
@[expose] def l2 : List Native.Gen := zN ++ hW_b3
@[expose] def r2 : List Native.Gen := hW_b3 ++ zN ++ Q_b3
@[expose] def l3 : List Native.Gen := b1N ++ bi1N
@[expose] def r3 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1), (l2, r2), (l3, r3)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq
