module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef

/-! # Order certificate for Conway group Co₂: indices 55–59 -/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK_55 : OrderOK ⟨55, by decide⟩ := by decide +kernel

theorem ordersOK_56 : OrderOK ⟨56, by decide⟩ := by decide +kernel

theorem ordersOK_57 : OrderOK ⟨57, by decide⟩ := by decide +kernel

theorem ordersOK_58 : OrderOK ⟨58, by decide⟩ := by decide +kernel

theorem ordersOK_59 : OrderOK ⟨59, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.Co2M
