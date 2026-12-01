module

public import LeanEval.Ore.Sporadic.BD.P3A.PermCheck

/-!
# P3A: kernel checks, part 1 — the codes of `c, c⁻¹, d, d⁻¹` and of `b`
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem code_c : repXC Cw = cc := by decide +kernel
theorem code_ci : repXC (invX Cw) = ci := by decide +kernel
theorem code_d : repXC Dw = dd := by decide +kernel
theorem code_di : repXC (invX Dw) = di := by decide +kernel

end CFSG.LeanEval.Ore.P3A
