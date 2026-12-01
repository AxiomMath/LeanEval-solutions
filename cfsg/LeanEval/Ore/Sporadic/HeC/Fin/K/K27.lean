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

theorem pre27 : PreB 27 = true := by decide +kernel

theorem lv27_0 : okRange (cfgP 27 27) (AN 27 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv27_1 : okForced (cfgP 27 27) (AN 27 1) 1 (forcedTs DH (csN 27) (frcN 27) posH 1 []) = true := by
  decide +kernel

theorem lv27_2 : okRange (cfgP 27 27) (AN 27 2) 2 0 (DH.cnt 2) = true := by
  decide +kernel

theorem lv27_3 : okRange (cfgP 27 27) (AN 27 3) 3 0 (DH.cnt 3) = true := by
  decide +kernel

theorem lv27_4 : okRange (cfgP 27 27) (AN 27 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls27 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 27) (frcN 27) posH i [],
    okT (cfgP 27 27) (AN 27 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 27) (frcN 27) posH _ _ (by decide) lv27_0
  · exact okForced_spec lv27_1
  · exact lvl_unforced DH (csN 27) (frcN 27) posH _ _ (by decide) lv27_2
  · exact lvl_unforced DH (csN 27) (frcN 27) posH _ _ (by decide) lv27_3
  · exact lvl_unforced DH (csN 27) (frcN 27) posH _ _ (by decide) lv27_4

end CFSG.LeanEval.Ore.HeC
