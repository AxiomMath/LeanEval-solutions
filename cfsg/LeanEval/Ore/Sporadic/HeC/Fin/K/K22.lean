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

theorem pre22 : PreB 22 = true := by decide +kernel

theorem lv22_0 : okRange (cfgP 22 22) (AN 22 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv22_1 : okForced (cfgP 22 22) (AN 22 1) 1 (forcedTs DH (csN 22) (frcN 22) posH 1 []) = true := by
  decide +kernel

theorem lv22_2 : okForced (cfgP 22 22) (AN 22 2) 2 (forcedTs DH (csN 22) (frcN 22) posH 2 []) = true := by
  decide +kernel

theorem lv22_3 : okRange (cfgP 22 22) (AN 22 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv22_4 : okRange (cfgP 22 22) (AN 22 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls22 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 22) (frcN 22) posH i [],
    okT (cfgP 22 22) (AN 22 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 22) (frcN 22) posH _ _ (by decide) lv22_0
  · exact okForced_spec lv22_1
  · exact okForced_spec lv22_2
  · exact lvl_unforced DH (csN 22) (frcN 22) posH _ _ (by decide) lv22_3
  · exact lvl_unforced DH (csN 22) (frcN 22) posH _ _ (by decide) lv22_4

end CFSG.LeanEval.Ore.HeC
