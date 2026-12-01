module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.Words


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdZW

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B

@[expose] def l0 : List Native.Gen := zN ++ wN
@[expose] def r0 : List Native.Gen := wN ++ zN
@[expose] def l1 : List Native.Gen := zN ++ zN
@[expose] def r1 : List Native.Gen := []
@[expose] def l2 : List Native.Gen := wN ++ wN
@[expose] def r2 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1), (l2, r2)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdZW
