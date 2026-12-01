module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.G27.Words

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.G27.idPow.1
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.G27.idPow.2
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.G27.idRel.1
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.G27.idRel.2

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id
