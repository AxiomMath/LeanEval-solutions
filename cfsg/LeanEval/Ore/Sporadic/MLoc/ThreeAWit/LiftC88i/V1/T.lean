module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.V1.C

/-! chunk predicate of `LiftC88i.V1` -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.V1.cp

/-- the `k`-th chunk check -/
@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.pp1) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.V1.cp
