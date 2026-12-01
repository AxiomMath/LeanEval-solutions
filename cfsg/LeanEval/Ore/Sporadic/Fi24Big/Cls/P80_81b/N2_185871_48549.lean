module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_48549_99671 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,48549),(false,2,99671)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_48549_125488 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,48549),(false,2,125488)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_48549_20934 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,48549),(false,2,20934)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_48549 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,48549)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,48549)] [[(false,2,99671)],[(false,2,125488)],[(false,2,20934)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_48549_99671
      · exact P80_81b_N3_185871_48549_125488
      · exact P80_81b_N3_185871_48549_20934)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
