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

theorem pre26 : PreB 26 = true := by decide +kernel

theorem lv26_0 : okRange (cfgP 26 26) (AN 26 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv26_1 : okForced (cfgP 26 26) (AN 26 1) 1 (forcedTs DH (csN 26) (frcN 26) posH 1 []) = true := by
  decide +kernel

theorem lv26_2 : okForced (cfgP 26 26) (AN 26 2) 2 (forcedTs DH (csN 26) (frcN 26) posH 2 []) = true := by
  decide +kernel

theorem lv26_3 : okRange (cfgP 26 26) (AN 26 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv26_4 : okForced (cfgP 26 26) (AN 26 4) 4 (forcedTs DH (csN 26) (frcN 26) posH 4 []) = true := by
  decide +kernel

theorem hcls26 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 26) (frcN 26) posH i [],
    okT (cfgP 26 26) (AN 26 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 26) (frcN 26) posH _ _ (by decide) lv26_0
  · exact okForced_spec lv26_1
  · exact okForced_spec lv26_2
  · exact lvl_unforced DH (csN 26) (frcN 26) posH _ _ (by decide) lv26_3
  · exact okForced_spec lv26_4

end CFSG.LeanEval.Ore.HeC
