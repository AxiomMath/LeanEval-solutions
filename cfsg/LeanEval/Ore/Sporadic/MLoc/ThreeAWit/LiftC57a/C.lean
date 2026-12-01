module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.CBase
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.ChainCmd
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Cw.G0
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Cw.G1
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Cw.G2
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Cw.G3
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Cw.G4
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Cw.G5
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

#kc_chain_gen_plan CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.pp 1467 per 1
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp Xf X 1467
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp Af A 1467
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp Wf W 1467
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp CH CH 1470

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp
