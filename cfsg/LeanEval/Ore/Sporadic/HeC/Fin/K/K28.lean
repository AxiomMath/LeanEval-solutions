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

theorem pre28 : PreB 28 = true := by decide +kernel

theorem lv28_0 : okRange (cfgP 28 28) (AN 28 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv28_1 : okForced (cfgP 28 28) (AN 28 1) 1 (forcedTs DH (csN 28) (frcN 28) posH 1 []) = true := by
  decide +kernel

theorem lv28_2 : okForced (cfgP 28 28) (AN 28 2) 2 (forcedTs DH (csN 28) (frcN 28) posH 2 []) = true := by
  decide +kernel

theorem lv28_3 : okRange (cfgP 28 28) (AN 28 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv28_4 : okRange (cfgP 28 28) (AN 28 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls28 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 28) (frcN 28) posH i [],
    okT (cfgP 28 28) (AN 28 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 28) (frcN 28) posH _ _ (by decide) lv28_0
  · exact okForced_spec lv28_1
  · exact okForced_spec lv28_2
  · exact lvl_unforced DH (csN 28) (frcN 28) posH _ _ (by decide) lv28_3
  · exact lvl_unforced DH (csN 28) (frcN 28) posH _ _ (by decide) lv28_4

end CFSG.LeanEval.Ore.HeC
