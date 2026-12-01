module

public import LeanEval.Ore.Sporadic.M7S.Data.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDTX.T2
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp.t 0 291

end
