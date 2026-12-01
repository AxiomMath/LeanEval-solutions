module

public import LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.C
import CFSG.Certificates.Kernel.Common.Each

public section

set_option maxRecDepth 200000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.cp

@[expose] noncomputable def t (k : Nat) : Bool :=
  CFSG.KC.KDense.chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T
    (CFSG.KC.KDense.Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.pp) S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.Cg17.Kd17.cp.t 0 179

end
