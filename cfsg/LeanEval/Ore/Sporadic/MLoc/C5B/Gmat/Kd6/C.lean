module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.CBase
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.ChainCmd
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W0
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W1
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W2
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W3
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W4
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W5
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W6
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W7
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W8
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W9
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W10
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W11
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W12
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W13
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W14
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W15
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W16
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W17
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W18
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W19
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W20
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W21
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W22
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.Cw.W23
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

#kc_chain_gen_plan CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.pp 591 per 4
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp Xf X 591
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp Af A 591
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp Wf W 591
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp CH CH 603

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.cp
