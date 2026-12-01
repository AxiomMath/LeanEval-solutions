module

public import LeanEval.Ore.Sporadic.Fi22b.LabelDefs

/-!
# `Fi22`: the label-invariance check holds

`tOK_true`: the Boolean check `tOK` of `Fi22b/LabelDefs.lean` evaluates to `true` (kernel
evaluation, `decide +kernel`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

/-- The label-invariance check `tOK` passes. -/
theorem tOK_true : tOK = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
