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

theorem pre18 : PreB 18 = true := by decide +kernel

theorem lv18_0 : okRange (cfgP 18 18) (AN 18 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv18_1 : okForced (cfgP 18 18) (AN 18 1) 1 (forcedTs DH (csN 18) (frcN 18) posH 1 []) = true := by
  decide +kernel

theorem lv18_2 : okForced (cfgP 18 18) (AN 18 2) 2 (forcedTs DH (csN 18) (frcN 18) posH 2 []) = true := by
  decide +kernel

theorem lv18_3 : okRange (cfgP 18 18) (AN 18 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv18_4 : okForced (cfgP 18 18) (AN 18 4) 4 (forcedTs DH (csN 18) (frcN 18) posH 4 []) = true := by
  decide +kernel

theorem hcls18 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 18) (frcN 18) posH i [],
    okT (cfgP 18 18) (AN 18 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 18) (frcN 18) posH _ _ (by decide) lv18_0
  · exact okForced_spec lv18_1
  · exact okForced_spec lv18_2
  · exact lvl_unforced DH (csN 18) (frcN 18) posH _ _ (by decide) lv18_3
  · exact okForced_spec lv18_4

end CFSG.LeanEval.Ore.HeC
