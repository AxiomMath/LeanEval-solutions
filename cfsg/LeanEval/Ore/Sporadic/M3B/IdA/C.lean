module

public import LeanEval.Ore.Sporadic.M3B.IdA.CBase
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.ChainCmd
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G0
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G1
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G2
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G3
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G4
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G5
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G6
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G7
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G8
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G9
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G10
public import LeanEval.Ore.Sporadic.M3B.IdA.Cw.G11
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

#kc_chain_gen_plan CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.pp 891 per 2
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp Xf X 891
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp Af A 891
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp Wf W 891
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp CH CH 897

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdA.cp
