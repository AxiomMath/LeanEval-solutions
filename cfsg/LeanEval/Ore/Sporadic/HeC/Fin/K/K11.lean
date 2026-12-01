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

theorem pre11 : PreB 11 = true := by decide +kernel

theorem lv11_0 : okRange (cfgP 11 11) (AN 11 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv11_1 : okForced (cfgP 11 11) (AN 11 1) 1 (forcedTs DH (csN 11) (frcN 11) posH 1 []) = true := by
  decide +kernel

theorem lv11_2 : okForced (cfgP 11 11) (AN 11 2) 2 (forcedTs DH (csN 11) (frcN 11) posH 2 []) = true := by
  decide +kernel

theorem lv11_3 : okRange (cfgP 11 11) (AN 11 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv11_4 : okForced (cfgP 11 11) (AN 11 4) 4 (forcedTs DH (csN 11) (frcN 11) posH 4 []) = true := by
  decide +kernel

theorem hcls11 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 11) (frcN 11) posH i [],
    okT (cfgP 11 11) (AN 11 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 11) (frcN 11) posH _ _ (by decide) lv11_0
  · exact okForced_spec lv11_1
  · exact okForced_spec lv11_2
  · exact lvl_unforced DH (csN 11) (frcN 11) posH _ _ (by decide) lv11_3
  · exact okForced_spec lv11_4

end CFSG.LeanEval.Ore.HeC
