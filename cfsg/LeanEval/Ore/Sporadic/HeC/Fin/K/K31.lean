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

theorem pre31 : PreB 31 = true := by decide +kernel

theorem lv31_0 : okRange (cfgP 31 31) (AN 31 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv31_1 : okForced (cfgP 31 31) (AN 31 1) 1 (forcedTs DH (csN 31) (frcN 31) posH 1 []) = true := by
  decide +kernel

theorem lv31_2 : okForced (cfgP 31 31) (AN 31 2) 2 (forcedTs DH (csN 31) (frcN 31) posH 2 []) = true := by
  decide +kernel

theorem lv31_3 : okRange (cfgP 31 31) (AN 31 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv31_4 : okRange (cfgP 31 31) (AN 31 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls31 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 31) (frcN 31) posH i [],
    okT (cfgP 31 31) (AN 31 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 31) (frcN 31) posH _ _ (by decide) lv31_0
  · exact okForced_spec lv31_1
  · exact okForced_spec lv31_2
  · exact lvl_unforced DH (csN 31) (frcN 31) posH _ _ (by decide) lv31_3
  · exact lvl_unforced DH (csN 31) (frcN 31) posH _ _ (by decide) lv31_4

end CFSG.LeanEval.Ore.HeC
