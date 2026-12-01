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

theorem pre20 : PreB 20 = true := by decide +kernel

theorem lv20_0 : okRange (cfgP 20 20) (AN 20 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv20_1 : okForced (cfgP 20 20) (AN 20 1) 1 (forcedTs DH (csN 20) (frcN 20) posH 1 []) = true := by
  decide +kernel

theorem lv20_2 : okForced (cfgP 20 20) (AN 20 2) 2 (forcedTs DH (csN 20) (frcN 20) posH 2 []) = true := by
  decide +kernel

theorem lv20_3 : okRange (cfgP 20 20) (AN 20 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv20_4 : okForced (cfgP 20 20) (AN 20 4) 4 (forcedTs DH (csN 20) (frcN 20) posH 4 []) = true := by
  decide +kernel

theorem hcls20 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 20) (frcN 20) posH i [],
    okT (cfgP 20 20) (AN 20 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 20) (frcN 20) posH _ _ (by decide) lv20_0
  · exact okForced_spec lv20_1
  · exact okForced_spec lv20_2
  · exact lvl_unforced DH (csN 20) (frcN 20) posH _ _ (by decide) lv20_3
  · exact okForced_spec lv20_4

end CFSG.LeanEval.Ore.HeC
