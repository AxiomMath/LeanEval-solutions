module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_245251_206605 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,245251),(false,2,206605)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_245251_145671 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,245251),(false,2,145671)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_245251_142448 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,245251),(false,2,142448)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_245251 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,245251)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,245251)] [[(false,2,206605)],[(false,2,145671)],[(false,2,142448)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_245251_206605
      · exact P80_81b_N3_161335_245251_145671
      · exact P80_81b_N3_161335_245251_142448)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
