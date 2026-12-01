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

theorem pre3 : PreB 3 = true := by decide +kernel

theorem lv3_0 : okRange (cfgP 3 3) (AN 3 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv3_1 : okForced (cfgP 3 3) (AN 3 1) 1 (forcedTs DH (csN 3) (frcN 3) posH 1 []) = true := by
  decide +kernel

theorem lv3_2 : okForced (cfgP 3 3) (AN 3 2) 2 (forcedTs DH (csN 3) (frcN 3) posH 2 []) = true := by
  decide +kernel

theorem lv3_3 : okRange (cfgP 3 3) (AN 3 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv3_4 : okRange (cfgP 3 3) (AN 3 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls3 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 3) (frcN 3) posH i [],
    okT (cfgP 3 3) (AN 3 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 3) (frcN 3) posH _ _ (by decide) lv3_0
  · exact okForced_spec lv3_1
  · exact okForced_spec lv3_2
  · exact lvl_unforced DH (csN 3) (frcN 3) posH _ _ (by decide) lv3_3
  · exact lvl_unforced DH (csN 3) (frcN 3) posH _ _ (by decide) lv3_4

end CFSG.LeanEval.Ore.HeC
