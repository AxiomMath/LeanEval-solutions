module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf: the literal code `cD4` is the code of `Wg wD4` -/

@[expose] public section

set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B.N3

theorem cD4_ok : Wc wD4 = cD4 := by decide +kernel

end CFSG.LeanEval.Ore.M
