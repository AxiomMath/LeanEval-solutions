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

theorem pre9 : PreB 9 = true := by decide +kernel

theorem lv9_0 : okRange (cfgP 9 9) (AN 9 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv9_1 : okForced (cfgP 9 9) (AN 9 1) 1 (forcedTs DH (csN 9) (frcN 9) posH 1 []) = true := by
  decide +kernel

theorem lv9_2 : okForced (cfgP 9 9) (AN 9 2) 2 (forcedTs DH (csN 9) (frcN 9) posH 2 []) = true := by
  decide +kernel

theorem lv9_3 : okForced (cfgP 9 9) (AN 9 3) 3 (forcedTs DH (csN 9) (frcN 9) posH 3 []) = true := by
  decide +kernel

theorem lv9_4 : okRange (cfgP 9 9) (AN 9 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls9 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 9) (frcN 9) posH i [],
    okT (cfgP 9 9) (AN 9 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 9) (frcN 9) posH _ _ (by decide) lv9_0
  · exact okForced_spec lv9_1
  · exact okForced_spec lv9_2
  · exact okForced_spec lv9_3
  · exact lvl_unforced DH (csN 9) (frcN 9) posH _ _ (by decide) lv9_4

end CFSG.LeanEval.Ore.HeC
