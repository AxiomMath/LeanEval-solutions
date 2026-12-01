module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr2
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_D

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- fixed points of the conjugate of `92` among `[13000, 13500)` are in `F92` -/
theorem fc_26 : ((List.range 500).all fun i => !(Nat.blt (13000 + i) 31671) ||
    (!(Fi23Tab.fast.path.ev c92 (13000 + i) == 13000 + i) || F92.contains (13000 + i))) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
