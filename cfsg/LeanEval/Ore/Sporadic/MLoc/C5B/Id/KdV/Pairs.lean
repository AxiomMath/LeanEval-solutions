module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.WordsV
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Words

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.KdV

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id.c5_vp ++ CFSG.LeanEval.Ore.M.C5B.Id.c5_cjv
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.C5B.Id.c5_cjv ++ CFSG.LeanEval.Ore.M.C5B.Id.xW

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.KdV
