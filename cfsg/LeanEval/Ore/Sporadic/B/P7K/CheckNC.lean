module

public import LeanEval.Ore.Sporadic.B.P7K.Central

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

theorem allNC : (List.range 27).all chkNC = true := by decide +kernel

theorem nc_all : ∀ c < 27, chkNC c = true := fun c hc =>
  List.all_eq_true.1 allNC c (List.mem_range.2 hc)

end CFSG.LeanEval.Ore.P7K
