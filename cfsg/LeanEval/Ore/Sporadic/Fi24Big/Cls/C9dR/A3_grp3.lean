module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g3 : ∀ p ∈ [(32760, 278), (33038, 277), (33315, 276), (33591, 271), (33862, 269), (34131, 274), (34405, 272), (34677, 273), (34950, 276), (35226, 277), (35503, 274), (35777, 275), (36052, 270), (36322, 273), (36595, 265), (36860, 267), (37127, 270), (37397, 279), (37676, 276), (37952, 274), (38226, 271), (38497, 265), (38762, 272), (39034, 275), (39309, 274), (39583, 272), (39855, 277), (40132, 275), (40407, 269), (40676, 274), (40950, 269), (41219, 274), (41493, 273), (41766, 275), (42041, 274), (42315, 275), (42590, 269), (42859, 272), (43131, 275), (43406, 275)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c120
  · exact C9dR_a3_c121
  · exact C9dR_a3_c122
  · exact C9dR_a3_c123
  · exact C9dR_a3_c124
  · exact C9dR_a3_c125
  · exact C9dR_a3_c126
  · exact C9dR_a3_c127
  · exact C9dR_a3_c128
  · exact C9dR_a3_c129
  · exact C9dR_a3_c130
  · exact C9dR_a3_c131
  · exact C9dR_a3_c132
  · exact C9dR_a3_c133
  · exact C9dR_a3_c134
  · exact C9dR_a3_c135
  · exact C9dR_a3_c136
  · exact C9dR_a3_c137
  · exact C9dR_a3_c138
  · exact C9dR_a3_c139
  · exact C9dR_a3_c140
  · exact C9dR_a3_c141
  · exact C9dR_a3_c142
  · exact C9dR_a3_c143
  · exact C9dR_a3_c144
  · exact C9dR_a3_c145
  · exact C9dR_a3_c146
  · exact C9dR_a3_c147
  · exact C9dR_a3_c148
  · exact C9dR_a3_c149
  · exact C9dR_a3_c150
  · exact C9dR_a3_c151
  · exact C9dR_a3_c152
  · exact C9dR_a3_c153
  · exact C9dR_a3_c154
  · exact C9dR_a3_c155
  · exact C9dR_a3_c156
  · exact C9dR_a3_c157
  · exact C9dR_a3_c158
  · exact C9dR_a3_c159

end CFSG.LeanEval.Ore.Fi24S
