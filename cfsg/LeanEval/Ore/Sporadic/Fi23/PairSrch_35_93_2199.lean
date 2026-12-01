module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- Fi23 pair search chunk: classes 35, 93, candidates [21990, 22000) (generated) -/
theorem sc_35_93_2199 : ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * 2199)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
