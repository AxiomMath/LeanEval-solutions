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

theorem pre1 : PreB 1 = true := by decide +kernel

theorem lv1_0 : okRange (cfgP 1 1) (AN 1 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv1_1 : okForced (cfgP 1 1) (AN 1 1) 1 (forcedTs DH (csN 1) (frcN 1) posH 1 []) = true := by
  decide +kernel

theorem lv1_2 : okRange (cfgP 1 1) (AN 1 2) 2 0 (DH.cnt 2) = true := by
  decide +kernel

theorem lv1_3 : okRange (cfgP 1 1) (AN 1 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv1_4 : okRange (cfgP 1 1) (AN 1 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls1 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 1) (frcN 1) posH i [],
    okT (cfgP 1 1) (AN 1 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 1) (frcN 1) posH _ _ (by decide) lv1_0
  · exact okForced_spec lv1_1
  · exact lvl_unforced DH (csN 1) (frcN 1) posH _ _ (by decide) lv1_2
  · exact lvl_unforced DH (csN 1) (frcN 1) posH _ _ (by decide) lv1_3
  · exact lvl_unforced DH (csN 1) (frcN 1) posH _ _ (by decide) lv1_4

end CFSG.LeanEval.Ore.HeC
