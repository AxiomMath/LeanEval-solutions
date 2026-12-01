module

public import CFSG.Certificates.Kernel.KDenseP.Norton.Run
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.ThreeBInputs
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.WordCheck
public import CFSG.Certificates.Kernel.Common.Chain
public import Certificates.Data.Kernel.KDenseP.Chunk
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd
public import CFSG.Certificates.Kernel.Common.Repo
import CFSG.Certificates.Kernel.Common.Each
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.Defs

public section

set_option maxRecDepth 100000

open CFSG.KC.KDenseP.Norton in
@[expose] def CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA.P : Prs := tri CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.eqsA []

@[expose] noncomputable def CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA.run := CFSG.KD.NRT.runP CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA.P

#kc_chain_gen_states CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA.run CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA.P 1464
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA Xf X 1464
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA Af A 1464
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA Wf W 1464
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA CH CH 1467

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

@[expose] noncomputable def t (k : Nat) : Bool := CFSG.KD.NRT.chkP P S (CH k)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA

#kc_each CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.cA.t 0 1467

end
