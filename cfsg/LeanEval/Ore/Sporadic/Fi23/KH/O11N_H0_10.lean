module

public import LeanEval.Ore.Sporadic.Fi23.KH.O11N

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

/-- `H0` chunk 10: level-2 candidates `22998 ..< 25344` below the hard level-0 representative (model cost 1807344) -/
theorem n11h0_10 : (((n11Cfg.Ts 2 n11P0).drop 22998).take 2346).all
    (fun t => n11Cfg.subT 3 2 n11P0 t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
