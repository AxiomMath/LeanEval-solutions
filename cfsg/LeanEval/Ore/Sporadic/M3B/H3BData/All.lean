module

public import LeanEval.Ore.Sporadic.M3B.H3BData.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.H3BData.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDTH.T2
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.M3B.H3BData.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.H3BData.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.M3B.H3BData.cp.t 0 126

end
