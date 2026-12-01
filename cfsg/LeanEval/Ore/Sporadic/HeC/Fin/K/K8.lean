module

public import LeanEval.Ore.Sporadic.HeC.Fin.Defs
public import LeanEval.Ore.Sporadic.HeC.FinalLem
public import LeanEval.Ore.Sporadic.HeC.Cls

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

theorem pre8 : PreB 8 = true := by decide +kernel

theorem lv8_0 : okRange (cfgP 8 8) (AN 8 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv8_1 : okForced (cfgP 8 8) (AN 8 1) 1 (forcedTs DH (csN 8) (frcN 8) posH 1 []) = true := by
  decide +kernel

theorem lv8_2 : okForced (cfgP 8 8) (AN 8 2) 2 (forcedTs DH (csN 8) (frcN 8) posH 2 []) = true := by
  decide +kernel

theorem lv8_3 : okForced (cfgP 8 8) (AN 8 3) 3 (forcedTs DH (csN 8) (frcN 8) posH 3 []) = true := by
  decide +kernel

theorem lv8_4 : okRange (cfgP 8 8) (AN 8 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls8 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 8) (frcN 8) posH i [],
    okT (cfgP 8 8) (AN 8 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 8) (frcN 8) posH _ _ (by decide) lv8_0
  · exact okForced_spec lv8_1
  · exact okForced_spec lv8_2
  · exact okForced_spec lv8_3
  · exact lvl_unforced DH (csN 8) (frcN 8) posH _ _ (by decide) lv8_4

end CFSG.LeanEval.Ore.HeC
