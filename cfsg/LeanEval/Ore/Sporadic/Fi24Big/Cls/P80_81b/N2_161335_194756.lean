module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_194756_108583 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,194756),(false,2,108583)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_194756_127610 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,194756),(false,2,127610)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_194756_123681 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,194756),(false,2,123681)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_194756 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,194756)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,194756)] [[(false,2,108583)],[(false,2,127610)],[(false,2,123681)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_194756_108583
      · exact P80_81b_N3_161335_194756_127610
      · exact P80_81b_N3_161335_194756_123681)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
