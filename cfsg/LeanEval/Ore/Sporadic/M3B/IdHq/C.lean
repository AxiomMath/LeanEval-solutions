module

public import LeanEval.Ore.Sporadic.M3B.IdHq.CBase
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.ChainCmd
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G0
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G1
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G2
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G3
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G4
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G5
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G6
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G7
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G8
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G9
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G10
public import LeanEval.Ore.Sporadic.M3B.IdHq.Cw.G11
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

#kc_chain_gen_plan CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.pp 519 per 4
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp Xf X 519
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp Af A 519
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp Wf W 519
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp CH CH 531

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp
