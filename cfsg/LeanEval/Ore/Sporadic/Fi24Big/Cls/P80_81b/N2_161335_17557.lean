module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_17557_101501 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,17557),(false,2,101501)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_17557_153152 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,17557),(false,2,153152)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_17557_208297 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,17557),(false,2,208297)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_17557 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,17557)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,17557)] [[(false,2,101501)],[(false,2,153152)],[(false,2,208297)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_17557_101501
      · exact P80_81b_N3_161335_17557_153152
      · exact P80_81b_N3_161335_17557_208297)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
