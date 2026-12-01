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

theorem pre6 : PreB 6 = true := by decide +kernel

theorem lv6_0 : okRange (cfgP 6 6) (AN 6 0) 0 0 (DH.cnt 0) = true := by
  decide +kernel

theorem lv6_1 : okForced (cfgP 6 6) (AN 6 1) 1 (forcedTs DH (csN 6) (frcN 6) posH 1 []) = true := by
  decide +kernel

theorem lv6_2 : okRange (cfgP 6 6) (AN 6 2) 2 0 (DH.cnt 2) = true := by
  decide +kernel

theorem lv6_3 : okForced (cfgP 6 6) (AN 6 3) 3 (forcedTs DH (csN 6) (frcN 6) posH 3 []) = true := by
  decide +kernel

theorem lv6_4 : okRange (cfgP 6 6) (AN 6 4) 4 0 (DH.cnt 4) = true := by
  decide +kernel

theorem hcls6 : ∀ i < 5, ∀ t ∈ forcedTs DH (csN 6) (frcN 6) posH i [],
    okT (cfgP 6 6) (AN 6 i) i t = true := by
  intro i hi
  interval_cases i
  · exact lvl_unforced DH (csN 6) (frcN 6) posH _ _ (by decide) lv6_0
  · exact okForced_spec lv6_1
  · exact lvl_unforced DH (csN 6) (frcN 6) posH _ _ (by decide) lv6_2
  · exact okForced_spec lv6_3
  · exact lvl_unforced DH (csN 6) (frcN 6) posH _ _ (by decide) lv6_4

end CFSG.LeanEval.Ore.HeC
