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

theorem pre17 : PreB 17 = true := by decide +kernel

theorem lv17_0 : okRange (cfgP 17 17) (AN 17 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv17_1 : okForced (cfgP 17 17) (AN 17 1) 1 (forcedTs DH (csN 17) (frcN 17) posH 1 []) = true := by
  decide +kernel

theorem lv17_2 : okForced (cfgP 17 17) (AN 17 2) 2 (forcedTs DH (csN 17) (frcN 17) posH 2 []) = true := by
  decide +kernel

theorem lv17_3 : okForced (cfgP 17 17) (AN 17 3) 3 (forcedTs DH (csN 17) (frcN 17) posH 3 []) = true := by
  decide +kernel

theorem lv17_4 : okRange (cfgP 17 17) (AN 17 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls17 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 17) (frcN 17) posH i [],
    okT (cfgP 17 17) (AN 17 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 17) (frcN 17) posH _ _ (by decide) lv17_0
  · exact okForced_spec lv17_1
  · exact okForced_spec lv17_2
  · exact okForced_spec lv17_3
  · exact lvl_unforced DH (csN 17) (frcN 17) posH _ _ (by decide) lv17_4

end CFSG.LeanEval.Ore.HeC
