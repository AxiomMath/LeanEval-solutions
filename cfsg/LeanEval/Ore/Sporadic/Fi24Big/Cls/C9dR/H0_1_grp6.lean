module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g6 : ∀ p ∈ [(65743, 271), (66014, 269), (66283, 258), (66541, 276), (66817, 271), (67088, 270), (67358, 275), (67633, 277), (67910, 271), (68181, 277), (68458, 277), (68735, 267), (69002, 271), (69273, 274), (69547, 274), (69821, 281), (70102, 270), (70372, 274), (70646, 273), (70919, 272), (71191, 267), (71458, 273), (71731, 274), (72005, 280), (72285, 277), (72562, 276), (72838, 266), (73104, 279), (73383, 277), (73660, 279), (73939, 260), (74199, 271), (74470, 274), (74744, 262), (75006, 267), (75273, 272), (75545, 266), (75811, 273), (76084, 273), (76357, 272)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c240
  · exact C9dR_h0_1_c241
  · exact C9dR_h0_1_c242
  · exact C9dR_h0_1_c243
  · exact C9dR_h0_1_c244
  · exact C9dR_h0_1_c245
  · exact C9dR_h0_1_c246
  · exact C9dR_h0_1_c247
  · exact C9dR_h0_1_c248
  · exact C9dR_h0_1_c249
  · exact C9dR_h0_1_c250
  · exact C9dR_h0_1_c251
  · exact C9dR_h0_1_c252
  · exact C9dR_h0_1_c253
  · exact C9dR_h0_1_c254
  · exact C9dR_h0_1_c255
  · exact C9dR_h0_1_c256
  · exact C9dR_h0_1_c257
  · exact C9dR_h0_1_c258
  · exact C9dR_h0_1_c259
  · exact C9dR_h0_1_c260
  · exact C9dR_h0_1_c261
  · exact C9dR_h0_1_c262
  · exact C9dR_h0_1_c263
  · exact C9dR_h0_1_c264
  · exact C9dR_h0_1_c265
  · exact C9dR_h0_1_c266
  · exact C9dR_h0_1_c267
  · exact C9dR_h0_1_c268
  · exact C9dR_h0_1_c269
  · exact C9dR_h0_1_c270
  · exact C9dR_h0_1_c271
  · exact C9dR_h0_1_c272
  · exact C9dR_h0_1_c273
  · exact C9dR_h0_1_c274
  · exact C9dR_h0_1_c275
  · exact C9dR_h0_1_c276
  · exact C9dR_h0_1_c277
  · exact C9dR_h0_1_c278
  · exact C9dR_h0_1_c279

end CFSG.LeanEval.Ore.Fi24S
