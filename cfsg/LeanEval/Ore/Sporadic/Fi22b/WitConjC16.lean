module

public import LeanEval.Ore.Sporadic.Fi22b.WitConjDefs

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked evaluation of one witness class (shard 16 of 19 of `witOK`/`witOK2`).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem witChk_16 :
    (mc (mc (repXC (witH.getD 16 [])) (witCQ.getD 16 0)) (repXC (invX (witH.getD 16 []))) ==
      repXC (xW.getD (witK.getD 16 0) [])) = true ∧
    (mc (mc (repXC (invX (witH.getD 16 []))) (repXC (xW.getD (witK.getD 16 0) [])))
      (repXC (witH.getD 16 [])) == witCQ.getD 16 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
