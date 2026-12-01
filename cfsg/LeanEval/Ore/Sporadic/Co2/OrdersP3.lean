module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 15–19 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_15 : OrderOK ⟨15, by decide⟩ := by decide +kernel

theorem ordersOK_16 : OrderOK ⟨16, by decide⟩ := by decide +kernel

theorem ordersOK_17 : OrderOK ⟨17, by decide⟩ := by decide +kernel

theorem ordersOK_18 : OrderOK ⟨18, by decide⟩ := by decide +kernel

theorem ordersOK_19 : OrderOK ⟨19, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
