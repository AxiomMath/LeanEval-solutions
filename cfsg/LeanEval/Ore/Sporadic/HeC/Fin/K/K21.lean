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

theorem pre21 : PreB 21 = true := by decide +kernel

theorem lv21_0 : okRange (cfgP 21 21) (AN 21 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv21_1 : okForced (cfgP 21 21) (AN 21 1) 1 (forcedTs DH (csN 21) (frcN 21) posH 1 []) = true := by
  decide +kernel

theorem lv21_2 : okRange (cfgP 21 21) (AN 21 2) 2 0 (DH.cnt 2) = true := by
  decide +kernel

theorem lv21_3 : okRange (cfgP 21 21) (AN 21 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv21_4 : okRange (cfgP 21 21) (AN 21 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls21 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 21) (frcN 21) posH i [],
    okT (cfgP 21 21) (AN 21 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 21) (frcN 21) posH _ _ (by decide) lv21_0
  · exact okForced_spec lv21_1
  · exact lvl_unforced DH (csN 21) (frcN 21) posH _ _ (by decide) lv21_2
  · exact lvl_unforced DH (csN 21) (frcN 21) posH _ _ (by decide) lv21_3
  · exact lvl_unforced DH (csN 21) (frcN 21) posH _ _ (by decide) lv21_4

end CFSG.LeanEval.Ore.HeC
