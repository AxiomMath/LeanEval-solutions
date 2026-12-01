module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.V2.C

/-! chunk predicate of `LiftC74d.V2` -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.V2.cp

/-- the `k`-th chunk check -/
@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.pp2) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.V2.cp
