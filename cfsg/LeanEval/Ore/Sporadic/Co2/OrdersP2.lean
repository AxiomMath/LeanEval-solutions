module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 10–14 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_10 : OrderOK ⟨10, by decide⟩ := by decide +kernel

theorem ordersOK_11 : OrderOK ⟨11, by decide⟩ := by decide +kernel

theorem ordersOK_12 : OrderOK ⟨12, by decide⟩ := by decide +kernel

theorem ordersOK_13 : OrderOK ⟨13, by decide⟩ := by decide +kernel

theorem ordersOK_14 : OrderOK ⟨14, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
