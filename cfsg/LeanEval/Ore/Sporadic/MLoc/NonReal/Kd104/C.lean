module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.CBase
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.ChainCmd
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G0
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G1
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G2
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G3
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G4
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G5
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G6
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G7
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G8
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G9
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G10
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G11
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G12
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G13
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G14
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G15
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G16
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G17
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G18
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G19
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G20
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G21
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G22
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G23
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G24
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G25
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G26
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G27
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G28
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G29
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G30
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G31
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G32
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.Cw.G33
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

#kc_chain_gen_plan CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.pp 1746 per 68
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp Xf X 1746
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp Af A 1746
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp Wf W 1746
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp CH CH 1950

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104.cp
