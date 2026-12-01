module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W41F.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W41F.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W41F.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W41F.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W41F.cp.t 0 412

end
