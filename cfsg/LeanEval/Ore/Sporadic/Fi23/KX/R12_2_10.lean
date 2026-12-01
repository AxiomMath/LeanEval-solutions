module

public import LeanEval.Ore.Sporadic.Fi23.KX.R12D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

theorem r12_2_10 : (((r12cfg.Ts 2 r12cfg.E.idC).drop 15000).take 1500).all (r12cfg.clsT r12A 2) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
