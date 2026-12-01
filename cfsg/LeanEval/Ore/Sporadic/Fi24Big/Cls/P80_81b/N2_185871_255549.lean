module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_255549_177920 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,255549),(false,2,177920)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_255549_214891 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,255549),(false,2,214891)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_255549_208059 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,255549),(false,2,208059)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_255549 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,255549)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,255549)] [[(false,2,177920)],[(false,2,214891)],[(false,2,208059)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_255549_177920
      · exact P80_81b_N3_185871_255549_214891
      · exact P80_81b_N3_185871_255549_208059)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
