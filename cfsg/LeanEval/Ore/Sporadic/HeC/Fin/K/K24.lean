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

theorem pre24 : PreB 24 = true := by decide +kernel

theorem lv24_0 : okRange (cfgP 24 24) (AN 24 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv24_1 : okForced (cfgP 24 24) (AN 24 1) 1 (forcedTs DH (csN 24) (frcN 24) posH 1 []) = true := by
  decide +kernel

theorem lv24_2 : okForced (cfgP 24 24) (AN 24 2) 2 (forcedTs DH (csN 24) (frcN 24) posH 2 []) = true := by
  decide +kernel

theorem lv24_3 : okRange (cfgP 24 24) (AN 24 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv24_4 : okRange (cfgP 24 24) (AN 24 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls24 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 24) (frcN 24) posH i [],
    okT (cfgP 24 24) (AN 24 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 24) (frcN 24) posH _ _ (by decide) lv24_0
  · exact okForced_spec lv24_1
  · exact okForced_spec lv24_2
  · exact lvl_unforced DH (csN 24) (frcN 24) posH _ _ (by decide) lv24_3
  · exact lvl_unforced DH (csN 24) (frcN 24) posH _ _ (by decide) lv24_4

end CFSG.LeanEval.Ore.HeC
