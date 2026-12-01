module

public import LeanEval.Ore.Sporadic.Fi23.KX.R12D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r12_h1_3136_18 : (((r12cfg.Ts 2 [(false, 1, 3136)]).drop (1000 * 18)).take 1000).all (fun t' => r12cfg.subT 3 2 [(false, 1, 3136)] t' == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
