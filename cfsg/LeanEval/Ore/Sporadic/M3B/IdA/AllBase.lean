module

public import LeanEval.Ore.Sporadic.M3B.IdA.C

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp
