module

public import LeanEval.Ore.Sporadic.Fi23.KH.O11N

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem n11a_2_16 : ((((forcedTs Fi23Tab.fast.path n11Cs n11Frc Fi23Tab.fast.pos 2 []).drop 19136).take 1196).all (Asm.clsToC n11Ord n11Frc n11Cs (n11A 2) (n11V 2) 2)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
