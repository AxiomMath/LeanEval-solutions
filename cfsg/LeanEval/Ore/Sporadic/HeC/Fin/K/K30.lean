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

theorem pre30 : PreB 30 = true := by decide +kernel

theorem lv30_0 : okRange (cfgP 30 30) (AN 30 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv30_1 : okForced (cfgP 30 30) (AN 30 1) 1 (forcedTs DH (csN 30) (frcN 30) posH 1 []) = true := by
  decide +kernel

theorem lv30_2 : okForced (cfgP 30 30) (AN 30 2) 2 (forcedTs DH (csN 30) (frcN 30) posH 2 []) = true := by
  decide +kernel

theorem lv30_3 : okRange (cfgP 30 30) (AN 30 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv30_4 : okRange (cfgP 30 30) (AN 30 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls30 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 30) (frcN 30) posH i [],
    okT (cfgP 30 30) (AN 30 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 30) (frcN 30) posH _ _ (by decide) lv30_0
  · exact okForced_spec lv30_1
  · exact okForced_spec lv30_2
  · exact lvl_unforced DH (csN 30) (frcN 30) posH _ _ (by decide) lv30_3
  · exact lvl_unforced DH (csN 30) (frcN 30) posH _ _ (by decide) lv30_4

end CFSG.LeanEval.Ore.HeC
