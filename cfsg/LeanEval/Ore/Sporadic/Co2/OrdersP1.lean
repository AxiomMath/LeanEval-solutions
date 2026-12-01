module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 5–9 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_5 : OrderOK ⟨5, by decide⟩ := by decide +kernel

theorem ordersOK_6 : OrderOK ⟨6, by decide⟩ := by decide +kernel

theorem ordersOK_7 : OrderOK ⟨7, by decide⟩ := by decide +kernel

theorem ordersOK_8 : OrderOK ⟨8, by decide⟩ := by decide +kernel

theorem ordersOK_9 : OrderOK ⟨9, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
