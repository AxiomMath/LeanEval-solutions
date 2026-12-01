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

theorem pre7 : PreB 7 = true := by decide +kernel

theorem lv7_0 : okRange (cfgP 7 7) (AN 7 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv7_1 : okForced (cfgP 7 7) (AN 7 1) 1 (forcedTs DH (csN 7) (frcN 7) posH 1 []) = true := by
  decide +kernel

theorem lv7_2 : okRange (cfgP 7 7) (AN 7 2) 2 0 (DH.cnt 2) = true := by
  decide +kernel

theorem lv7_3 : okRange (cfgP 7 7) (AN 7 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv7_4 : okRange (cfgP 7 7) (AN 7 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls7 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 7) (frcN 7) posH i [],
    okT (cfgP 7 7) (AN 7 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 7) (frcN 7) posH _ _ (by decide) lv7_0
  · exact okForced_spec lv7_1
  · exact lvl_unforced DH (csN 7) (frcN 7) posH _ _ (by decide) lv7_2
  · exact lvl_unforced DH (csN 7) (frcN 7) posH _ _ (by decide) lv7_3
  · exact lvl_unforced DH (csN 7) (frcN 7) posH _ _ (by decide) lv7_4

end CFSG.LeanEval.Ore.HeC
