module

public import CFSG.Certificates.Kernel.KDense.Data.Tab
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import CFSG.Certificates.Kernel.Common.Chain
public import CFSG.Certificates.Kernel.Common.Repo
public import Certificates.Data.Kernel.KDense.Chunk
public import LeanEval.Ore.Sporadic.M3B.IdQg.Pairs

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp

open CFSG.KC.KDense

@[expose] noncomputable def run (σ c : Nat) (s : St) : St :=
  CFSG.KC.KDense.run CFSG.KD.KDF.F CFSG.KD.KDT.T (Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.pp σ)
    (f20 c (nat_lit 1)) (f20 c (nat_lit 2)) s

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp

#kc_chain_gen_states CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp.run CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.pp 1656 per 276
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp Xf X 1656
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp Af A 1656
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp Wf W 1656
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp CH CH 2484

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp
