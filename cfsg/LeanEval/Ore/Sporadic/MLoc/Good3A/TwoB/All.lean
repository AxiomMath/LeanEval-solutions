module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Good3A.TwoB.cp.t 0 21

end
