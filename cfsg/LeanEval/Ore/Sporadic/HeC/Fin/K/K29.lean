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

theorem pre29 : PreB 29 = true := by decide +kernel

theorem lv29_0 : okRange (cfgP 29 29) (AN 29 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv29_1 : okForced (cfgP 29 29) (AN 29 1) 1 (forcedTs DH (csN 29) (frcN 29) posH 1 []) = true := by
  decide +kernel

theorem lv29_2 : okForced (cfgP 29 29) (AN 29 2) 2 (forcedTs DH (csN 29) (frcN 29) posH 2 []) = true := by
  decide +kernel

theorem lv29_3 : okRange (cfgP 29 29) (AN 29 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv29_4 : okRange (cfgP 29 29) (AN 29 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls29 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 29) (frcN 29) posH i [],
    okT (cfgP 29 29) (AN 29 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 29) (frcN 29) posH _ _ (by decide) lv29_0
  · exact okForced_spec lv29_1
  · exact okForced_spec lv29_2
  · exact lvl_unforced DH (csN 29) (frcN 29) posH _ _ (by decide) lv29_3
  · exact lvl_unforced DH (csN 29) (frcN 29) posH _ _ (by decide) lv29_4

end CFSG.LeanEval.Ore.HeC
