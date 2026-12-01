module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 0–4 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_0 : OrderOK ⟨0, by decide⟩ := by decide +kernel

theorem ordersOK_1 : OrderOK ⟨1, by decide⟩ := by decide +kernel

theorem ordersOK_2 : OrderOK ⟨2, by decide⟩ := by decide +kernel

theorem ordersOK_3 : OrderOK ⟨3, by decide⟩ := by decide +kernel

theorem ordersOK_4 : OrderOK ⟨4, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
