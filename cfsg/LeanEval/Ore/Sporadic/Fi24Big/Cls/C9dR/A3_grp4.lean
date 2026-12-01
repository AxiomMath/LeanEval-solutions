module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g4 : ∀ p ∈ [(43681, 276), (43957, 274), (44231, 271), (44502, 276), (44778, 268), (45046, 275), (45321, 269), (45590, 273), (45863, 273), (46136, 273), (46409, 264), (46673, 270), (46943, 283), (47226, 270), (47496, 274), (47770, 273), (48043, 277), (48320, 273), (48593, 272), (48865, 276), (49141, 276), (49417, 277), (49694, 278), (49972, 274), (50246, 276), (50522, 273), (50795, 269), (51064, 279), (51343, 277), (51620, 278), (51898, 273), (52171, 271), (52442, 276), (52718, 274), (52992, 279), (53271, 273), (53544, 269), (53813, 278), (54091, 276), (54367, 275)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c160
  · exact C9dR_a3_c161
  · exact C9dR_a3_c162
  · exact C9dR_a3_c163
  · exact C9dR_a3_c164
  · exact C9dR_a3_c165
  · exact C9dR_a3_c166
  · exact C9dR_a3_c167
  · exact C9dR_a3_c168
  · exact C9dR_a3_c169
  · exact C9dR_a3_c170
  · exact C9dR_a3_c171
  · exact C9dR_a3_c172
  · exact C9dR_a3_c173
  · exact C9dR_a3_c174
  · exact C9dR_a3_c175
  · exact C9dR_a3_c176
  · exact C9dR_a3_c177
  · exact C9dR_a3_c178
  · exact C9dR_a3_c179
  · exact C9dR_a3_c180
  · exact C9dR_a3_c181
  · exact C9dR_a3_c182
  · exact C9dR_a3_c183
  · exact C9dR_a3_c184
  · exact C9dR_a3_c185
  · exact C9dR_a3_c186
  · exact C9dR_a3_c187
  · exact C9dR_a3_c188
  · exact C9dR_a3_c189
  · exact C9dR_a3_c190
  · exact C9dR_a3_c191
  · exact C9dR_a3_c192
  · exact C9dR_a3_c193
  · exact C9dR_a3_c194
  · exact C9dR_a3_c195
  · exact C9dR_a3_c196
  · exact C9dR_a3_c197
  · exact C9dR_a3_c198
  · exact C9dR_a3_c199

end CFSG.LeanEval.Ore.Fi24S
