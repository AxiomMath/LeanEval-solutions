module

public import LeanEval.Ore.Sporadic.ONS.Cls2.c16cDef

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.c16c
open CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem validB_cs : validB cs = true := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem validB_hc : validB hc = true := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem hi1 : (fun w => onPath.ev cs w)^[e1] 0 = 1 := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem hi2 : (fun w => onPath.ev cs w)^[e2] 0 = 2 := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem hchk : ∀ j < 3, onPath.ev cs j =
    onPath.ev (invPath hc) (pi (repApp U V (piInv (onPath.ev hc j)))) := by decide +kernel

end CFSG.LeanEval.Ore.ONS.c16c
