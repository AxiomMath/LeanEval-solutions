module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- Fi23 pair search chunk: classes 56, 95, candidates [21000, 22000) (generated) -/
theorem sc_56_95_21 : ((((cfgP ⟨56, by decide⟩ ⟨95, by decide⟩).Ts 0 []).drop (1000 * 21)).take 1000).all
    (fun t => (cfgP ⟨56, by decide⟩ ⟨95, by decide⟩).subT 5 0 [] t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
