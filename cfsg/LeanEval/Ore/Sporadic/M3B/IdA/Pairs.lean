module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.Words


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443

@[expose] def l0 : List Native.Gen := b2N ++ bi2N
@[expose] def r0 : List Native.Gen := []
@[expose] def l1 : List Native.Gen := powL 5 aWord
@[expose] def r1 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA
