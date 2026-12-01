module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g2 : ∀ p ∈ [(21827, 278), (22105, 272), (22377, 269), (22646, 273), (22919, 273), (23192, 270), (23462, 279), (23741, 271), (24012, 276), (24288, 275), (24563, 274), (24837, 271), (25108, 276), (25384, 271), (25655, 278), (25933, 270), (26203, 274), (26477, 273), (26750, 275), (27025, 264), (27289, 277), (27566, 277), (27843, 270), (28113, 272), (28385, 270), (28655, 274), (28929, 273), (29202, 274), (29476, 271), (29747, 277), (30024, 276), (30300, 275), (30575, 276), (30851, 274), (31125, 272), (31397, 273), (31670, 272), (31942, 276), (32218, 271), (32489, 271)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c80
  · exact C9dR_a3_c81
  · exact C9dR_a3_c82
  · exact C9dR_a3_c83
  · exact C9dR_a3_c84
  · exact C9dR_a3_c85
  · exact C9dR_a3_c86
  · exact C9dR_a3_c87
  · exact C9dR_a3_c88
  · exact C9dR_a3_c89
  · exact C9dR_a3_c90
  · exact C9dR_a3_c91
  · exact C9dR_a3_c92
  · exact C9dR_a3_c93
  · exact C9dR_a3_c94
  · exact C9dR_a3_c95
  · exact C9dR_a3_c96
  · exact C9dR_a3_c97
  · exact C9dR_a3_c98
  · exact C9dR_a3_c99
  · exact C9dR_a3_c100
  · exact C9dR_a3_c101
  · exact C9dR_a3_c102
  · exact C9dR_a3_c103
  · exact C9dR_a3_c104
  · exact C9dR_a3_c105
  · exact C9dR_a3_c106
  · exact C9dR_a3_c107
  · exact C9dR_a3_c108
  · exact C9dR_a3_c109
  · exact C9dR_a3_c110
  · exact C9dR_a3_c111
  · exact C9dR_a3_c112
  · exact C9dR_a3_c113
  · exact C9dR_a3_c114
  · exact C9dR_a3_c115
  · exact C9dR_a3_c116
  · exact C9dR_a3_c117
  · exact C9dR_a3_c118
  · exact C9dR_a3_c119

end CFSG.LeanEval.Ore.Fi24S
