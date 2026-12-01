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

theorem pre15 : PreB 15 = true := by decide +kernel

theorem lv15_0 : okRange (cfgP 15 15) (AN 15 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv15_1 : okForced (cfgP 15 15) (AN 15 1) 1 (forcedTs DH (csN 15) (frcN 15) posH 1 []) = true := by
  decide +kernel

theorem lv15_2 : okForced (cfgP 15 15) (AN 15 2) 2 (forcedTs DH (csN 15) (frcN 15) posH 2 []) = true := by
  decide +kernel

theorem lv15_3 : okRange (cfgP 15 15) (AN 15 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv15_4 : okRange (cfgP 15 15) (AN 15 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls15 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 15) (frcN 15) posH i [],
    okT (cfgP 15 15) (AN 15 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 15) (frcN 15) posH _ _ (by decide) lv15_0
  · exact okForced_spec lv15_1
  · exact okForced_spec lv15_2
  · exact lvl_unforced DH (csN 15) (frcN 15) posH _ _ (by decide) lv15_3
  · exact lvl_unforced DH (csN 15) (frcN 15) posH _ _ (by decide) lv15_4

end CFSG.LeanEval.Ore.HeC
