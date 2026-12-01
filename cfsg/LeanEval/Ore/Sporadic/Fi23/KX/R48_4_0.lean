module

public import LeanEval.Ore.Sporadic.Fi23.KX.R48D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r48_4_0 : (((r48cfg.Ts 4 r48cfg.E.idC).drop (1260 * 0)).take 1260).all (r48cfg.clsT r48A 4) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
