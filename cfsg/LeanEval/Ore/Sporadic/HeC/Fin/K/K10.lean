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

theorem pre10 : PreB 10 = true := by decide +kernel

theorem lv10_0 : okRange (cfgP 10 10) (AN 10 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv10_1 : okForced (cfgP 10 10) (AN 10 1) 1 (forcedTs DH (csN 10) (frcN 10) posH 1 []) = true := by
  decide +kernel

theorem lv10_2 : okForced (cfgP 10 10) (AN 10 2) 2 (forcedTs DH (csN 10) (frcN 10) posH 2 []) = true := by
  decide +kernel

theorem lv10_3 : okRange (cfgP 10 10) (AN 10 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv10_4 : okForced (cfgP 10 10) (AN 10 4) 4 (forcedTs DH (csN 10) (frcN 10) posH 4 []) = true := by
  decide +kernel

theorem hcls10 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 10) (frcN 10) posH i [],
    okT (cfgP 10 10) (AN 10 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 10) (frcN 10) posH _ _ (by decide) lv10_0
  · exact okForced_spec lv10_1
  · exact okForced_spec lv10_2
  · exact lvl_unforced DH (csN 10) (frcN 10) posH _ _ (by decide) lv10_3
  · exact okForced_spec lv10_4

end CFSG.LeanEval.Ore.HeC
