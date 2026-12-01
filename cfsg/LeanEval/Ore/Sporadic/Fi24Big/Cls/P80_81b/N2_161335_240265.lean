module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_240265_45868 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,240265),(false,2,45868)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_240265_106027 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,240265),(false,2,106027)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_240265_7488 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,240265),(false,2,7488)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_240265 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,240265)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,240265)] [[(false,2,45868)],[(false,2,106027)],[(false,2,7488)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_240265_45868
      · exact P80_81b_N3_161335_240265_106027
      · exact P80_81b_N3_161335_240265_7488)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
