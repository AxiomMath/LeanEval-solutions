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

theorem pre16 : PreB 16 = true := by decide +kernel

theorem lv16_0 : okRange (cfgP 16 16) (AN 16 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv16_1 : okForced (cfgP 16 16) (AN 16 1) 1 (forcedTs DH (csN 16) (frcN 16) posH 1 []) = true := by
  decide +kernel

theorem lv16_2 : okForced (cfgP 16 16) (AN 16 2) 2 (forcedTs DH (csN 16) (frcN 16) posH 2 []) = true := by
  decide +kernel

theorem lv16_3 : okForced (cfgP 16 16) (AN 16 3) 3 (forcedTs DH (csN 16) (frcN 16) posH 3 []) = true := by
  decide +kernel

theorem lv16_4 : okRange (cfgP 16 16) (AN 16 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls16 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 16) (frcN 16) posH i [],
    okT (cfgP 16 16) (AN 16 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 16) (frcN 16) posH _ _ (by decide) lv16_0
  · exact okForced_spec lv16_1
  · exact okForced_spec lv16_2
  · exact okForced_spec lv16_3
  · exact lvl_unforced DH (csN 16) (frcN 16) posH _ _ (by decide) lv16_4

end CFSG.LeanEval.Ore.HeC
