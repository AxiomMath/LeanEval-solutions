module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.PLetters


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443



@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  gramPairs ++ gramPairs ++ gramPairs

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg
