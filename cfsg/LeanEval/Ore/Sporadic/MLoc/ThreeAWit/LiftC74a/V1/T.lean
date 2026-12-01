module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.V1.C

/-! chunk predicate of `LiftC74a.V1` -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.V1.cp

/-- the `k`-th chunk check -/
@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.pp1) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.V1.cp
