module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_26115_106076 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,26115),(false,2,106076)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_26115_122151 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,26115),(false,2,122151)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_26115_143178 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,26115),(false,2,143178)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_26115 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,26115)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,26115)] [[(false,2,106076)],[(false,2,122151)],[(false,2,143178)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_26115_106076
      · exact P80_81b_N3_161335_26115_122151
      · exact P80_81b_N3_161335_26115_143178)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
