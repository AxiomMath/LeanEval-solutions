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

theorem pre13 : PreB 13 = true := by decide +kernel

theorem lv13_0 : okRange (cfgP 13 13) (AN 13 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv13_1 : okForced (cfgP 13 13) (AN 13 1) 1 (forcedTs DH (csN 13) (frcN 13) posH 1 []) = true := by
  decide +kernel

theorem lv13_2 : okForced (cfgP 13 13) (AN 13 2) 2 (forcedTs DH (csN 13) (frcN 13) posH 2 []) = true := by
  decide +kernel

theorem lv13_3 : okRange (cfgP 13 13) (AN 13 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv13_4 : okRange (cfgP 13 13) (AN 13 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls13 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 13) (frcN 13) posH i [],
    okT (cfgP 13 13) (AN 13 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 13) (frcN 13) posH _ _ (by decide) lv13_0
  · exact okForced_spec lv13_1
  · exact okForced_spec lv13_2
  · exact lvl_unforced DH (csN 13) (frcN 13) posH _ _ (by decide) lv13_3
  · exact lvl_unforced DH (csN 13) (frcN 13) posH _ _ (by decide) lv13_4

end CFSG.LeanEval.Ore.HeC
