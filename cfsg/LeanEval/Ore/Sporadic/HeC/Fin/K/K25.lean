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

theorem pre25 : PreB 25 = true := by decide +kernel

theorem lv25_0 : okRange (cfgP 25 25) (AN 25 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv25_1 : okForced (cfgP 25 25) (AN 25 1) 1 (forcedTs DH (csN 25) (frcN 25) posH 1 []) = true := by
  decide +kernel

theorem lv25_2 : okForced (cfgP 25 25) (AN 25 2) 2 (forcedTs DH (csN 25) (frcN 25) posH 2 []) = true := by
  decide +kernel

theorem lv25_3 : okForced (cfgP 25 25) (AN 25 3) 3 (forcedTs DH (csN 25) (frcN 25) posH 3 []) = true := by
  decide +kernel

theorem lv25_4 : okRange (cfgP 25 25) (AN 25 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls25 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 25) (frcN 25) posH i [],
    okT (cfgP 25 25) (AN 25 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 25) (frcN 25) posH _ _ (by decide) lv25_0
  · exact okForced_spec lv25_1
  · exact okForced_spec lv25_2
  · exact okForced_spec lv25_3
  · exact lvl_unforced DH (csN 25) (frcN 25) posH _ _ (by decide) lv25_4

end CFSG.LeanEval.Ore.HeC
