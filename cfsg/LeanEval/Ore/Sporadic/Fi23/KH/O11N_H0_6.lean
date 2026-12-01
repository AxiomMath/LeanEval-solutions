module

public import LeanEval.Ore.Sporadic.Fi23.KH.O11N

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

/-- `H0` chunk 6: level-2 candidates `12490 ..< 15598` below the hard level-0 representative (model cost 1999754) -/
theorem n11h0_6 : (((n11Cfg.Ts 2 n11P0).drop 12490).take 3108).all
    (fun t => n11Cfg.subT 3 2 n11P0 t == 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi23S
