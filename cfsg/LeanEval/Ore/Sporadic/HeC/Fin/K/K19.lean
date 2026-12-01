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

theorem pre19 : PreB 19 = true := by decide +kernel

theorem lv19_0 : okRange (cfgP 19 19) (AN 19 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv19_1 : okForced (cfgP 19 19) (AN 19 1) 1 (forcedTs DH (csN 19) (frcN 19) posH 1 []) = true := by
  decide +kernel

theorem lv19_2 : okForced (cfgP 19 19) (AN 19 2) 2 (forcedTs DH (csN 19) (frcN 19) posH 2 []) = true := by
  decide +kernel

theorem lv19_3 : okRange (cfgP 19 19) (AN 19 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv19_4 : okRange (cfgP 19 19) (AN 19 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls19 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 19) (frcN 19) posH i [],
    okT (cfgP 19 19) (AN 19 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 19) (frcN 19) posH _ _ (by decide) lv19_0
  · exact okForced_spec lv19_1
  · exact okForced_spec lv19_2
  · exact lvl_unforced DH (csN 19) (frcN 19) posH _ _ (by decide) lv19_3
  · exact lvl_unforced DH (csN 19) (frcN 19) posH _ _ (by decide) lv19_4

end CFSG.LeanEval.Ore.HeC
