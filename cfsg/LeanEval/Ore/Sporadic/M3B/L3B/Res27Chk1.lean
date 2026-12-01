module

public import LeanEval.Ore.Sporadic.M3B.L3B.Res27Chk0

/-!
# `L3B` order `27`: the Jordan-basis certificate check (chunk 1)

`jord_ok_1` checks `chunk 1` (kernel).
-/

public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.L27

open CFSG.LeanEval.Ore.M3B.N3

theorem jord_ok_1 : ∀ i < 729, (mm (mm (elt (729 + i)) (elt (729 + i))) (elt (729 + i)) = cId ∨
    JChk (729 + i)) := by decide +kernel

end CFSG.LeanEval.Ore.M3B.L27
