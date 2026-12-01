module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 30–34 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_30 : OrderOK ⟨30, by decide⟩ := by decide +kernel

theorem ordersOK_31 : OrderOK ⟨31, by decide⟩ := by decide +kernel

theorem ordersOK_32 : OrderOK ⟨32, by decide⟩ := by decide +kernel

theorem ordersOK_33 : OrderOK ⟨33, by decide⟩ := by decide +kernel

theorem ordersOK_34 : OrderOK ⟨34, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
