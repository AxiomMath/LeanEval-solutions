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

theorem pre4 : PreB 4 = true := by decide +kernel

theorem lv4_0 : okRange (cfgP 4 4) (AN 4 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv4_1 : okForced (cfgP 4 4) (AN 4 1) 1 (forcedTs DH (csN 4) (frcN 4) posH 1 []) = true := by
  decide +kernel

theorem lv4_2 : okForced (cfgP 4 4) (AN 4 2) 2 (forcedTs DH (csN 4) (frcN 4) posH 2 []) = true := by
  decide +kernel

theorem lv4_3 : okRange (cfgP 4 4) (AN 4 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv4_4 : okForced (cfgP 4 4) (AN 4 4) 4 (forcedTs DH (csN 4) (frcN 4) posH 4 []) = true := by
  decide +kernel

theorem hcls4 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 4) (frcN 4) posH i [],
    okT (cfgP 4 4) (AN 4 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 4) (frcN 4) posH _ _ (by decide) lv4_0
  · exact okForced_spec lv4_1
  · exact okForced_spec lv4_2
  · exact lvl_unforced DH (csN 4) (frcN 4) posH _ _ (by decide) lv4_3
  · exact okForced_spec lv4_4

end CFSG.LeanEval.Ore.HeC
