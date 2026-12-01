module

public import CFSG.Certificates.Kernel.KDense.Data.Tab
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import CFSG.Certificates.Kernel.Common.Chain
public import CFSG.Certificates.Kernel.Common.Repo
public import Certificates.Data.Kernel.KDense.Chunk
public import LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.Pairs

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp

open CFSG.KC.KDense

@[expose] noncomputable def run (σ c : Nat) (s : St) : St :=
  CFSG.KC.KDense.run CFSG.KD.KDF.F CFSG.KD.KDT.T (Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.pp σ)
    (f20 c (nat_lit 1)) (f20 c (nat_lit 2)) s

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp

#kc_chain_gen CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp.run CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.pp 27 64 per 9
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp Xf X 270
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp Af A 270
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp Wf W 270
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp CH CH 297

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.cp
