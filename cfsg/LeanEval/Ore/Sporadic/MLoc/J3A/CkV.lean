module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Link
public import LeanEval.Ore.Sporadic.MLoc.J3A.Codes

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

theorem okV_true : okV LC = true := by decide +kernel

theorem okI_true : okI LC = true := by decide +kernel

theorem LC_zero : LC 0 = RB 23 := by decide +kernel

theorem LC_two : LC 2 = RB 24 := by decide +kernel

end CFSG.LeanEval.Ore.J3A
