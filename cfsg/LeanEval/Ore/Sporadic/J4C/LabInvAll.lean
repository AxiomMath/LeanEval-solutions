module

public import LeanEval.Ore.Sporadic.J4C.LabInv1_0
public import LeanEval.Ore.Sporadic.J4C.LabInv1_1
public import LeanEval.Ore.Sporadic.J4C.LabInv1_2
public import LeanEval.Ore.Sporadic.J4C.LabInv1_3
public import LeanEval.Ore.Sporadic.J4C.LabInv1_4
public import LeanEval.Ore.Sporadic.J4C.LabInv1_5
public import LeanEval.Ore.Sporadic.J4C.LabInv1_6
public import LeanEval.Ore.Sporadic.J4C.LabInv1_7
public import LeanEval.Ore.Sporadic.J4C.LabInv1_8
public import LeanEval.Ore.Sporadic.J4C.LabInv1_9
public import LeanEval.Ore.Sporadic.J4C.LabInv2_0
public import LeanEval.Ore.Sporadic.J4C.LabInv2_1
public import LeanEval.Ore.Sporadic.J4C.LabInv2_2
public import LeanEval.Ore.Sporadic.J4C.LabInv2_3
public import LeanEval.Ore.Sporadic.J4C.LabInv2_4
public import LeanEval.Ore.Sporadic.J4C.LabInv2_5
public import LeanEval.Ore.Sporadic.J4C.LabInv2_6
public import LeanEval.Ore.Sporadic.J4C.LabInv2_7
public import LeanEval.Ore.Sporadic.J4C.LabInv2_8
public import LeanEval.Ore.Sporadic.J4C.LabInv2_9

public section

namespace CFSG.LeanEval.Ore.J4C

theorem labInv_rows (F : Nat) {g : Nat} (hg : g = 1 ∨ g = 2)
    (hF : F = (if g = 1 then F1 else F2)) : True := trivial

end CFSG.LeanEval.Ore.J4C
