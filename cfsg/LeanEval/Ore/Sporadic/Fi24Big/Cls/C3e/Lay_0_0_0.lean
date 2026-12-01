module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_L_0_0_0 : List (ℕ × ℕ) := [(5092, 0), (58030, 0), (108772, 0), (118628, 0), (166993, 0), (230616, 0), (274984, 0), (294217, 0), (53556, 1), (78567, 1), (97482, 1), (157650, 1), (198987, 1), (227659, 1), (244978, 1), (262996, 1), (56643, 2), (63398, 2), (130076, 2), (191194, 2), (228231, 2), (279967, 2), (283208, 2), (32864, 3), (59624, 3), (94478, 3), (205093, 3), (243668, 3), (259389, 3), (274208, 3), (32535, 4), (122508, 4), (140726, 4), (173948, 4), (194845, 4), (208446, 4), (232489, 4), (283412, 4), (17942, 5), (68177, 5), (138203, 5), (206340, 5), (207798, 5), (223885, 5), (233462, 5), (280930, 5), (22284, 6), (42323, 6), (200806, 6), (234075, 6), (240247, 6), (252688, 6), (278639, 6), (21026, 7), (32491, 7), (66939, 7), (212282, 7), (222652, 7), (229434, 7), (252757, 7)]

theorem C3e_Lok_0_0_0 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 0)
    C3e_L_0_0_0 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
