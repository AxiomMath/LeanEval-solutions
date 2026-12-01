module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g6 : ∀ p ∈ [(65602, 274), (65876, 272), (66148, 273), (66421, 276), (66697, 268), (66965, 272), (67237, 274), (67511, 274), (67785, 274), (68059, 277), (68336, 274), (68610, 271), (68881, 275), (69156, 276), (69432, 276), (69708, 272), (69980, 274), (70254, 273), (70527, 275), (70802, 276), (71078, 272), (71350, 274), (71624, 274), (71898, 274), (72172, 272), (72444, 276), (72720, 273), (72993, 276), (73269, 275), (73544, 275), (73819, 277), (74096, 273), (74369, 271), (74640, 278), (74918, 275), (75193, 278), (75471, 276), (75747, 272), (76019, 274), (76293, 276)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c240
  · exact C9dR_a3_c241
  · exact C9dR_a3_c242
  · exact C9dR_a3_c243
  · exact C9dR_a3_c244
  · exact C9dR_a3_c245
  · exact C9dR_a3_c246
  · exact C9dR_a3_c247
  · exact C9dR_a3_c248
  · exact C9dR_a3_c249
  · exact C9dR_a3_c250
  · exact C9dR_a3_c251
  · exact C9dR_a3_c252
  · exact C9dR_a3_c253
  · exact C9dR_a3_c254
  · exact C9dR_a3_c255
  · exact C9dR_a3_c256
  · exact C9dR_a3_c257
  · exact C9dR_a3_c258
  · exact C9dR_a3_c259
  · exact C9dR_a3_c260
  · exact C9dR_a3_c261
  · exact C9dR_a3_c262
  · exact C9dR_a3_c263
  · exact C9dR_a3_c264
  · exact C9dR_a3_c265
  · exact C9dR_a3_c266
  · exact C9dR_a3_c267
  · exact C9dR_a3_c268
  · exact C9dR_a3_c269
  · exact C9dR_a3_c270
  · exact C9dR_a3_c271
  · exact C9dR_a3_c272
  · exact C9dR_a3_c273
  · exact C9dR_a3_c274
  · exact C9dR_a3_c275
  · exact C9dR_a3_c276
  · exact C9dR_a3_c277
  · exact C9dR_a3_c278
  · exact C9dR_a3_c279

end CFSG.LeanEval.Ore.Fi24S
