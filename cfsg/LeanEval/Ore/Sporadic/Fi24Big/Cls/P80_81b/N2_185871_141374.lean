module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_141374_145195 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,141374),(false,2,145195)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_141374_120999 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,141374),(false,2,120999)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_141374_125834 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,141374),(false,2,125834)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_141374 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,141374)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,141374)] [[(false,2,145195)],[(false,2,120999)],[(false,2,125834)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_141374_145195
      · exact P80_81b_N3_185871_141374_120999
      · exact P80_81b_N3_185871_141374_125834)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
