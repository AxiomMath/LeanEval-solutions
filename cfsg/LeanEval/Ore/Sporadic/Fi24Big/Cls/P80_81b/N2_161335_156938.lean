module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_156938_205516 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,156938),(false,2,205516)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_156938_184004 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,156938),(false,2,184004)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_156938_147807 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,156938),(false,2,147807)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_156938 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,156938)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,156938)] [[(false,2,205516)],[(false,2,184004)],[(false,2,147807)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_156938_205516
      · exact P80_81b_N3_161335_156938_184004
      · exact P80_81b_N3_161335_156938_147807)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
