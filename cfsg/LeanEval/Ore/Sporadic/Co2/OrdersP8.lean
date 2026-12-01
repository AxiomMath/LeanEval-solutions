module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 40–44 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_40 : OrderOK ⟨40, by decide⟩ := by decide +kernel

theorem ordersOK_41 : OrderOK ⟨41, by decide⟩ := by decide +kernel

theorem ordersOK_42 : OrderOK ⟨42, by decide⟩ := by decide +kernel

theorem ordersOK_43 : OrderOK ⟨43, by decide⟩ := by decide +kernel

theorem ordersOK_44 : OrderOK ⟨44, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
