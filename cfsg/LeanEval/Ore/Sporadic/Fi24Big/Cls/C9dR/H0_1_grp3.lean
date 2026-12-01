module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g3 : ∀ p ∈ [(32929, 275), (33204, 275), (33479, 271), (33750, 277), (34027, 276), (34303, 275), (34578, 271), (34849, 268), (35117, 271), (35388, 271), (35659, 281), (35940, 275), (36215, 272), (36487, 268), (36755, 275), (37030, 269), (37299, 279), (37578, 272), (37850, 274), (38124, 273), (38397, 269), (38666, 273), (38939, 274), (39213, 276), (39489, 277), (39766, 273), (40039, 274), (40313, 276), (40589, 274), (40863, 276), (41139, 275), (41414, 271), (41685, 275), (41960, 273), (42233, 276), (42509, 277), (42786, 273), (43059, 271), (43330, 276), (43606, 272)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c120
  · exact C9dR_h0_1_c121
  · exact C9dR_h0_1_c122
  · exact C9dR_h0_1_c123
  · exact C9dR_h0_1_c124
  · exact C9dR_h0_1_c125
  · exact C9dR_h0_1_c126
  · exact C9dR_h0_1_c127
  · exact C9dR_h0_1_c128
  · exact C9dR_h0_1_c129
  · exact C9dR_h0_1_c130
  · exact C9dR_h0_1_c131
  · exact C9dR_h0_1_c132
  · exact C9dR_h0_1_c133
  · exact C9dR_h0_1_c134
  · exact C9dR_h0_1_c135
  · exact C9dR_h0_1_c136
  · exact C9dR_h0_1_c137
  · exact C9dR_h0_1_c138
  · exact C9dR_h0_1_c139
  · exact C9dR_h0_1_c140
  · exact C9dR_h0_1_c141
  · exact C9dR_h0_1_c142
  · exact C9dR_h0_1_c143
  · exact C9dR_h0_1_c144
  · exact C9dR_h0_1_c145
  · exact C9dR_h0_1_c146
  · exact C9dR_h0_1_c147
  · exact C9dR_h0_1_c148
  · exact C9dR_h0_1_c149
  · exact C9dR_h0_1_c150
  · exact C9dR_h0_1_c151
  · exact C9dR_h0_1_c152
  · exact C9dR_h0_1_c153
  · exact C9dR_h0_1_c154
  · exact C9dR_h0_1_c155
  · exact C9dR_h0_1_c156
  · exact C9dR_h0_1_c157
  · exact C9dR_h0_1_c158
  · exact C9dR_h0_1_c159

end CFSG.LeanEval.Ore.Fi24S
