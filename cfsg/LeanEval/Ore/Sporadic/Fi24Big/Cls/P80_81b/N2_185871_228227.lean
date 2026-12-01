module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_228227_70543 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,228227),(false,2,70543)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_228227_119021 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,228227),(false,2,119021)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_228227_23708 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,228227),(false,2,23708)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_228227 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,228227)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,228227)] [[(false,2,70543)],[(false,2,119021)],[(false,2,23708)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_228227_70543
      · exact P80_81b_N3_185871_228227_119021
      · exact P80_81b_N3_185871_228227_23708)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
