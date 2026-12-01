module

public import LeanEval.Ore.Sporadic.J4C.Final3

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J4C

theorem cen_all : (List.range 64).all (fun k => cenOK (k + 1)) = true := by decide +kernel
theorem pm_all : PMETH.all pairOK = true := by decide +kernel
theorem cov_ok : pairCov = true := by decide +kernel
theorem sum_ok : 2661120 ≤ 1 + ∑ k : Fin 64, 2661120 / Nk (k.val + 1) := by decide +kernel

end CFSG.LeanEval.Ore.J4C
