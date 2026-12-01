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

theorem pre2 : PreB 2 = true := by decide +kernel

theorem lv2_0 : okRange (cfgP 2 2) (AN 2 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv2_1 : okForced (cfgP 2 2) (AN 2 1) 1 (forcedTs DH (csN 2) (frcN 2) posH 1 []) = true := by
  decide +kernel

theorem lv2_2 : okForced (cfgP 2 2) (AN 2 2) 2 (forcedTs DH (csN 2) (frcN 2) posH 2 []) = true := by
  decide +kernel

theorem lv2_3 : okRange (cfgP 2 2) (AN 2 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv2_4 : okRange (cfgP 2 2) (AN 2 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls2 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 2) (frcN 2) posH i [],
    okT (cfgP 2 2) (AN 2 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 2) (frcN 2) posH _ _ (by decide) lv2_0
  · exact okForced_spec lv2_1
  · exact okForced_spec lv2_2
  · exact lvl_unforced DH (csN 2) (frcN 2) posH _ _ (by decide) lv2_3
  · exact lvl_unforced DH (csN 2) (frcN 2) posH _ _ (by decide) lv2_4

end CFSG.LeanEval.Ore.HeC
