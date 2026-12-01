module

public import CFSG.Certificates.Kernel.KDenseP.Norton.Run
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.ThreeBInputs
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.WordCheck
public import CFSG.Certificates.Kernel.Common.Chain
public import Certificates.Data.Kernel.KDenseP.Chunk
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd
public import CFSG.Certificates.Kernel.Common.Repo
import CFSG.Certificates.Kernel.Common.Each
public import LeanEval.Ore.Sporadic.M3B.WordBridge.Pairs

public section

set_option maxRecDepth 100000

open CFSG.KC.KDenseP.Norton in
@[expose] def CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp.P : Prs := tri CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.eqs []

@[expose] noncomputable def CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp.run := CFSG.KD.NRT.runP CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp.P

#kc_chain_gen_states CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp.run CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp.P 240
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp Xf X 240
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp Af A 240
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp Wf W 240
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp CH CH 291

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

@[expose] noncomputable def t (k : Nat) : Bool := CFSG.KD.NRT.chkP P S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge.cp.t 0 291

end
