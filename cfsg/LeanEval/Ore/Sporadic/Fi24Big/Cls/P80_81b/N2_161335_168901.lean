module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_168901_50216 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,168901),(false,2,50216)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_168901_51726 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,168901),(false,2,51726)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_168901_187859 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,168901),(false,2,187859)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_168901 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,168901)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,168901)] [[(false,2,50216)],[(false,2,51726)],[(false,2,187859)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_168901_50216
      · exact P80_81b_N3_161335_168901_51726
      · exact P80_81b_N3_161335_168901_187859)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
