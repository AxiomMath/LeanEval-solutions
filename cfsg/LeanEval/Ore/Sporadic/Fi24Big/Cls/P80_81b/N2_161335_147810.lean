module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_147810_187744 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,147810),(false,2,187744)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_147810_194665 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,147810),(false,2,194665)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_147810_181562 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,147810),(false,2,181562)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_147810 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,147810)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,147810)] [[(false,2,187744)],[(false,2,194665)],[(false,2,181562)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_147810_187744
      · exact P80_81b_N3_161335_147810_194665
      · exact P80_81b_N3_161335_147810_181562)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
