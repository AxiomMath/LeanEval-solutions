module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- Fi23 pair search chunk: classes 43, 88, candidates [12000, 13000) (generated) -/
theorem sc_43_88_12 : ((((cfgP ⟨43, by decide⟩ ⟨88, by decide⟩).Ts 0 []).drop (1000 * 12)).take 1000).all
    (fun t => (cfgP ⟨43, by decide⟩ ⟨88, by decide⟩).subT 5 0 [] t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
