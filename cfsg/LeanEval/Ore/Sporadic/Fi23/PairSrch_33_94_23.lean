module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- Fi23 pair search chunk: classes 33, 94, candidates [23000, 24000) (generated) -/
theorem sc_33_94_23 : ((((cfgP ⟨33, by decide⟩ ⟨94, by decide⟩).Ts 0 []).drop (1000 * 23)).take 1000).all
    (fun t => (cfgP ⟨33, by decide⟩ ⟨94, by decide⟩).subT 5 0 [] t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
