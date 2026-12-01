module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g4 : ∀ p ∈ [(43878, 275), (44153, 269), (44422, 271), (44693, 271), (44964, 280), (45244, 280), (45524, 275), (45799, 280), (46079, 279), (46358, 277), (46635, 268), (46903, 273), (47176, 275), (47451, 277), (47728, 272), (48000, 275), (48275, 272), (48547, 275), (48822, 278), (49100, 273), (49373, 269), (49642, 276), (49918, 269), (50187, 264), (50451, 269), (50720, 268), (50988, 274), (51262, 271), (51533, 272), (51805, 268), (52073, 275), (52348, 271), (52619, 273), (52892, 277), (53169, 269), (53438, 273), (53711, 277), (53988, 274), (54262, 281), (54543, 273)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c160
  · exact C9dR_h0_1_c161
  · exact C9dR_h0_1_c162
  · exact C9dR_h0_1_c163
  · exact C9dR_h0_1_c164
  · exact C9dR_h0_1_c165
  · exact C9dR_h0_1_c166
  · exact C9dR_h0_1_c167
  · exact C9dR_h0_1_c168
  · exact C9dR_h0_1_c169
  · exact C9dR_h0_1_c170
  · exact C9dR_h0_1_c171
  · exact C9dR_h0_1_c172
  · exact C9dR_h0_1_c173
  · exact C9dR_h0_1_c174
  · exact C9dR_h0_1_c175
  · exact C9dR_h0_1_c176
  · exact C9dR_h0_1_c177
  · exact C9dR_h0_1_c178
  · exact C9dR_h0_1_c179
  · exact C9dR_h0_1_c180
  · exact C9dR_h0_1_c181
  · exact C9dR_h0_1_c182
  · exact C9dR_h0_1_c183
  · exact C9dR_h0_1_c184
  · exact C9dR_h0_1_c185
  · exact C9dR_h0_1_c186
  · exact C9dR_h0_1_c187
  · exact C9dR_h0_1_c188
  · exact C9dR_h0_1_c189
  · exact C9dR_h0_1_c190
  · exact C9dR_h0_1_c191
  · exact C9dR_h0_1_c192
  · exact C9dR_h0_1_c193
  · exact C9dR_h0_1_c194
  · exact C9dR_h0_1_c195
  · exact C9dR_h0_1_c196
  · exact C9dR_h0_1_c197
  · exact C9dR_h0_1_c198
  · exact C9dR_h0_1_c199

end CFSG.LeanEval.Ore.Fi24S
