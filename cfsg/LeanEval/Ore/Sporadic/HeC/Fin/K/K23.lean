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

theorem pre23 : PreB 23 = true := by decide +kernel

theorem lv23_0 : okRange (cfgP 23 23) (AN 23 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv23_1 : okForced (cfgP 23 23) (AN 23 1) 1 (forcedTs DH (csN 23) (frcN 23) posH 1 []) = true := by
  decide +kernel

theorem lv23_2 : okForced (cfgP 23 23) (AN 23 2) 2 (forcedTs DH (csN 23) (frcN 23) posH 2 []) = true := by
  decide +kernel

theorem lv23_3 : okRange (cfgP 23 23) (AN 23 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv23_4 : okRange (cfgP 23 23) (AN 23 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls23 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 23) (frcN 23) posH i [],
    okT (cfgP 23 23) (AN 23 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 23) (frcN 23) posH _ _ (by decide) lv23_0
  · exact okForced_spec lv23_1
  · exact okForced_spec lv23_2
  · exact lvl_unforced DH (csN 23) (frcN 23) posH _ _ (by decide) lv23_3
  · exact lvl_unforced DH (csN 23) (frcN 23) posH _ _ (by decide) lv23_4

end CFSG.LeanEval.Ore.HeC
