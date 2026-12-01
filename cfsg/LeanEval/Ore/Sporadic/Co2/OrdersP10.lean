module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 50–54 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_50 : OrderOK ⟨50, by decide⟩ := by decide +kernel

theorem ordersOK_51 : OrderOK ⟨51, by decide⟩ := by decide +kernel

theorem ordersOK_52 : OrderOK ⟨52, by decide⟩ := by decide +kernel

theorem ordersOK_53 : OrderOK ⟨53, by decide⟩ := by decide +kernel

theorem ordersOK_54 : OrderOK ⟨54, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
