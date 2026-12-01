module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N1_161335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N1_185871

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N0_ : P80_81b_cfg.sub 6 0 [] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 5 0 [] [[(false,0,161335)],[(false,0,185871)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact P80_81b_N1_161335
      · exact P80_81b_N1_185871)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
