module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 35–39 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_35 : OrderOK ⟨35, by decide⟩ := by decide +kernel

theorem ordersOK_36 : OrderOK ⟨36, by decide⟩ := by decide +kernel

theorem ordersOK_37 : OrderOK ⟨37, by decide⟩ := by decide +kernel

theorem ordersOK_38 : OrderOK ⟨38, by decide⟩ := by decide +kernel

theorem ordersOK_39 : OrderOK ⟨39, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
