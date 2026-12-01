module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 45–49 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_45 : OrderOK ⟨45, by decide⟩ := by decide +kernel

theorem ordersOK_46 : OrderOK ⟨46, by decide⟩ := by decide +kernel

theorem ordersOK_47 : OrderOK ⟨47, by decide⟩ := by decide +kernel

theorem ordersOK_48 : OrderOK ⟨48, by decide⟩ := by decide +kernel

theorem ordersOK_49 : OrderOK ⟨49, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
