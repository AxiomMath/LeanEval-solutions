module

public import LeanEval.Ore.Sporadic.Fi23.KX.R5D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r5_2_13 : (((r5cfg.Ts 2 r5cfg.E.idC).drop (1500 * 13)).take 1500).all (r5cfg.clsT r5A 2) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
