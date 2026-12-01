module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_197862_29936 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,197862),(false,2,29936)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_197862_84343 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,197862),(false,2,84343)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_197862_149741 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,197862),(false,2,149741)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_197862 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,197862)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,197862)] [[(false,2,29936)],[(false,2,84343)],[(false,2,149741)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_197862_29936
      · exact P80_81b_N3_185871_197862_84343
      · exact P80_81b_N3_185871_197862_149741)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
