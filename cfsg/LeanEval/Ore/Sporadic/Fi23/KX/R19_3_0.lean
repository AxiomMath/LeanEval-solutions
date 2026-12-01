module

public import LeanEval.Ore.Sporadic.Fi23.KX.R19D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r19_3_0 : (((r19cfg.Ts 3 r19cfg.E.idC).drop (288 * 0)).take 288).all (r19cfg.clsT r19A 3) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
