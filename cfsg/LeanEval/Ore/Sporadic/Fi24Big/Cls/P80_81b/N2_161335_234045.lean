module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_234045_67600 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,234045),(false,2,67600)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_234045_123963 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,234045),(false,2,123963)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_234045_190494 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,234045),(false,2,190494)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_234045 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,234045)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,234045)] [[(false,2,67600)],[(false,2,123963)],[(false,2,190494)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_234045_67600
      · exact P80_81b_N3_161335_234045_123963
      · exact P80_81b_N3_161335_234045_190494)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
