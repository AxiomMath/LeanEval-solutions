module

public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat0

/-! # Table rows 486-728 of type 0 -/

@[expose] public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

theorem rows0c : ∀ i < 243, RowOk 6 NL0 Tpl0 CTl0 Tls0.length tab0 (486 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B.N3
