module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_185871_216200_176158 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,216200),(false,2,176158)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_216200_162599 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,216200),(false,2,162599)] = 0 := by decide +kernel

theorem P80_81b_N3_185871_216200_23528 : P80_81b_cfg.sub 3 3 [(false,0,185871),(false,1,216200),(false,2,23528)] = 0 := by decide +kernel

theorem P80_81b_N2_185871_216200 : P80_81b_cfg.sub 4 2 [(false,0,185871),(false,1,216200)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,185871),(false,1,216200)] [[(false,2,176158)],[(false,2,162599)],[(false,2,23528)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_185871_216200_176158
      · exact P80_81b_N3_185871_216200_162599
      · exact P80_81b_N3_185871_216200_23528)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
