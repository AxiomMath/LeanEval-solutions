module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C7bM_hY0 : C7bM_Y0.all (fun y => chkY C7bM_cs y 0) = true := by
  decide +kernel

theorem C7bM_MVlt : C7bM_MV0 < 2 ^ 306936 := by
  decide +kernel

theorem C7bM_Am_eq : ∀ k < 6, C7bM_Am k = maskOf (C7bM_A k) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
