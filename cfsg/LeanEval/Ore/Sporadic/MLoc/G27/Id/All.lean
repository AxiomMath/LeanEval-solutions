module

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDTG.T2
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp.t 0 501

end
