module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g5 : ∀ p ∈ [(54642, 278), (54920, 276), (55196, 266), (55462, 278), (55740, 272), (56012, 270), (56282, 272), (56554, 277), (56831, 276), (57107, 274), (57381, 274), (57655, 272), (57927, 274), (58201, 279), (58480, 269), (58749, 271), (59020, 272), (59292, 276), (59568, 270), (59838, 280), (60118, 274), (60392, 278), (60670, 273), (60943, 273), (61216, 270), (61486, 274), (61760, 276), (62036, 273), (62309, 276), (62585, 280), (62865, 272), (63137, 279), (63416, 273), (63689, 274), (63963, 276), (64239, 270), (64509, 273), (64782, 273), (65055, 274), (65329, 273)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c200
  · exact C9dR_a3_c201
  · exact C9dR_a3_c202
  · exact C9dR_a3_c203
  · exact C9dR_a3_c204
  · exact C9dR_a3_c205
  · exact C9dR_a3_c206
  · exact C9dR_a3_c207
  · exact C9dR_a3_c208
  · exact C9dR_a3_c209
  · exact C9dR_a3_c210
  · exact C9dR_a3_c211
  · exact C9dR_a3_c212
  · exact C9dR_a3_c213
  · exact C9dR_a3_c214
  · exact C9dR_a3_c215
  · exact C9dR_a3_c216
  · exact C9dR_a3_c217
  · exact C9dR_a3_c218
  · exact C9dR_a3_c219
  · exact C9dR_a3_c220
  · exact C9dR_a3_c221
  · exact C9dR_a3_c222
  · exact C9dR_a3_c223
  · exact C9dR_a3_c224
  · exact C9dR_a3_c225
  · exact C9dR_a3_c226
  · exact C9dR_a3_c227
  · exact C9dR_a3_c228
  · exact C9dR_a3_c229
  · exact C9dR_a3_c230
  · exact C9dR_a3_c231
  · exact C9dR_a3_c232
  · exact C9dR_a3_c233
  · exact C9dR_a3_c234
  · exact C9dR_a3_c235
  · exact C9dR_a3_c236
  · exact C9dR_a3_c237
  · exact C9dR_a3_c238
  · exact C9dR_a3_c239

end CFSG.LeanEval.Ore.Fi24S
