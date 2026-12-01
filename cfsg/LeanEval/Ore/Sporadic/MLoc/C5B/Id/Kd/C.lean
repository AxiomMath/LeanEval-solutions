module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.CBase
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd6.ChainCmd
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G0
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G1
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G2
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G3
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G4
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G5
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G6
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G7
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G8
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G9
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G10
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G11
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G12
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G13
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G14
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G15
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G16
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G17
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G18
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G19
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G20
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G21
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G22
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G23
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G24
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G25
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G26
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G27
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G28
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G29
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G30
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G31
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G32
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G33
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G34
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G35
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G36
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.Cw.G37
public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

public section

set_option maxRecDepth 100000

#kc_chain_gen_plan CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.pp 1911 per 76
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp Xf X 1911
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp Af A 1911
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp Wf W 1911
#kc_select CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp CH CH 2139

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp

open CFSG.KC.KDense

@[expose] noncomputable def S (k : Nat) : St :=
  Bool.rec (motive := fun _ => St) ((fun j => mkSt (Xf j) (Af j) (Wf j)) (Nat.sub k 3))
    (CFSG.KD.KDF.I k) (Nat.blt k 3)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp
