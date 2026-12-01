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

theorem pre12 : PreB 12 = true := by decide +kernel

theorem lv12_0 : okRange (cfgP 12 12) (AN 12 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv12_1 : okForced (cfgP 12 12) (AN 12 1) 1 (forcedTs DH (csN 12) (frcN 12) posH 1 []) = true := by
  decide +kernel

theorem lv12_2 : okForced (cfgP 12 12) (AN 12 2) 2 (forcedTs DH (csN 12) (frcN 12) posH 2 []) = true := by
  decide +kernel

theorem lv12_3 : okRange (cfgP 12 12) (AN 12 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv12_4 : okRange (cfgP 12 12) (AN 12 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls12 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 12) (frcN 12) posH i [],
    okT (cfgP 12 12) (AN 12 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 12) (frcN 12) posH _ _ (by decide) lv12_0
  · exact okForced_spec lv12_1
  · exact okForced_spec lv12_2
  · exact lvl_unforced DH (csN 12) (frcN 12) posH _ _ (by decide) lv12_3
  · exact lvl_unforced DH (csN 12) (frcN 12) posH _ _ (by decide) lv12_4

end CFSG.LeanEval.Ore.HeC
