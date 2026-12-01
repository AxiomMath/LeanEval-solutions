module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- the candidate `2` of level 0 -/
theorem ss_2 : ((((Fi23Tab.fast.cfgR 8 F92 3 c58 c92).Ts 0 []).drop 2).take 1).all
    (fun t => (Fi23Tab.fast.cfgR 8 F92 3 c58 c92).subT 5 0 [] t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
