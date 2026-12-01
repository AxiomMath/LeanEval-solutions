module

public import CFSG.Certificates.Kernel.KDense.Data.Tab
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import CFSG.Certificates.Kernel.Common.Chain
public import CFSG.Certificates.Kernel.Common.Repo
public import Certificates.Data.Kernel.KDense.Chunk
public import LeanEval.Ore.Sporadic.MWord.TabX.BaseX
public import LeanEval.Ore.Sporadic.M7S.Data.Pairs

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp

open CFSG.KC.KDense

@[expose] noncomputable def run (σ c : Nat) (s : St) : St :=
  CFSG.KC.KDense.run CFSG.KD.KDF.F CFSG.KD.KDTX.T2 (Y443.words CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.pp σ)
    (f20 c (nat_lit 1)) (f20 c (nat_lit 2)) s

end CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp

#kc_chain_gen_states CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp.run CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.pp 267 per 8
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp Xf X 267
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp Af A 267
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp Wf W 267
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp CH CH 291

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp
