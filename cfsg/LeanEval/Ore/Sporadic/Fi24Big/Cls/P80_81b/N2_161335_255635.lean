module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_255635_190857 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,255635),(false,2,190857)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_255635_166628 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,255635),(false,2,166628)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_255635_138555 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,255635),(false,2,138555)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_255635 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,255635)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,255635)] [[(false,2,190857)],[(false,2,166628)],[(false,2,138555)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_255635_190857
      · exact P80_81b_N3_161335_255635_166628
      · exact P80_81b_N3_161335_255635_138555)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
