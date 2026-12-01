module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 25–29 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_25 : OrderOK ⟨25, by decide⟩ := by decide +kernel

theorem ordersOK_26 : OrderOK ⟨26, by decide⟩ := by decide +kernel

theorem ordersOK_27 : OrderOK ⟨27, by decide⟩ := by decide +kernel

theorem ordersOK_28 : OrderOK ⟨28, by decide⟩ := by decide +kernel

theorem ordersOK_29 : OrderOK ⟨29, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
