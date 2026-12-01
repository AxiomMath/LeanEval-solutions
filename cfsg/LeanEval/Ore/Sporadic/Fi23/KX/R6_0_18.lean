module

public import LeanEval.Ore.Sporadic.Fi23.KX.R6D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r6_0_18 : (((r6cfg.Ts 0 r6cfg.E.idC).drop (1500 * 18)).take 1500).all (r6cfg.clsT r6A 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
