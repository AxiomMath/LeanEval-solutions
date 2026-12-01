module

public import LeanEval.Ore.Sporadic.M3W.Data.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3W.Data.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDTY.T2
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.M3W.Data.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3W.Data.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.M3W.Data.cp.t 0 432

end
