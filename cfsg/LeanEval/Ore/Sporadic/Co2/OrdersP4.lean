module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 20–24 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_20 : OrderOK ⟨20, by decide⟩ := by decide +kernel

theorem ordersOK_21 : OrderOK ⟨21, by decide⟩ := by decide +kernel

theorem ordersOK_22 : OrderOK ⟨22, by decide⟩ := by decide +kernel

theorem ordersOK_23 : OrderOK ⟨23, by decide⟩ := by decide +kernel

theorem ordersOK_24 : OrderOK ⟨24, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
