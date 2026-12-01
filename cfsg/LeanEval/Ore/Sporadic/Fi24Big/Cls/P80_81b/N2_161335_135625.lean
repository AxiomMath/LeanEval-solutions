module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplitK

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P80_81b_N3_161335_135625_149523 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,135625),(false,2,149523)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_135625_209751 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,135625),(false,2,209751)] = 0 := by decide +kernel

theorem P80_81b_N3_161335_135625_157769 : P80_81b_cfg.sub 3 3 [(false,0,161335),(false,1,135625),(false,2,157769)] = 0 := by decide +kernel

theorem P80_81b_N2_161335_135625 : P80_81b_cfg.sub 4 2 [(false,0,161335),(false,1,135625)] = 0 :=
  sub_succ_zero_kids P80_81b_cfg 3 2 [(false,0,161335),(false,1,135625)] [[(false,2,149523)],[(false,2,209751)],[(false,2,157769)]]
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact P80_81b_N3_161335_135625_149523
      · exact P80_81b_N3_161335_135625_209751
      · exact P80_81b_N3_161335_135625_157769)
    (by decide +kernel)

end CFSG.LeanEval.Ore.Fi24S
