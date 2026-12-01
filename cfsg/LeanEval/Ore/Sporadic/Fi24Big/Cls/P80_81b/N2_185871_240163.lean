module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_240163_59266 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,240163),(false,2,59266)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_240163_213439 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,240163),(false,2,213439)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_240163_79650 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,240163),(false,2,79650)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_240163 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,240163)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,240163)] [[(false,2,59266)],[(false,2,213439)],[(false,2,79650)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_240163_59266
      · exact P80_81b_N3_185871_240163_213439
      · exact P80_81b_N3_185871_240163_79650)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
