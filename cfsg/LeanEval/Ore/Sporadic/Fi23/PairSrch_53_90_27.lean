module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- Fi23 pair search chunk: classes 53, 90, candidates [27000, 28000) (generated) -/
theorem sc_53_90_27 : ((((cfgP ⟨53, by decide⟩ ⟨90, by decide⟩).Ts 0 []).drop (1000 * 27)).take 1000).all
    (fun t => (cfgP ⟨53, by decide⟩ ⟨90, by decide⟩).subT 5 0 [] t == 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
