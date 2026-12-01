module

public import CFSG.Certificates.Kernel.KDense.Data.Tab
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import CFSG.Certificates.Kernel.Common.Chain
public import CFSG.Certificates.Kernel.Common.Repo
public import Certificates.Data.Kernel.KDense.Chunk
public import Certificates.Data.Kernel.KDense.Plan
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.TabG
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.Pairs

public section

set_option maxRecDepth 100000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp

open CFSG.KC.KDense

@[expose] noncomputable def run (σ c : Nat) (s : St) : St :=
  CFSG.KC.KDense.run CFSG.KD.KDF.F CFSG.KD.KDTG.T2 (Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.pp σ)
    (f20 c (nat_lit 1)) (f20 c (nat_lit 2)) s

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp

#kc_chain_gen CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp.run CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.pp 6 64
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp Xf X 495
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp Af A 495
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp Wf W 495
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp CH CH 501

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.cp
