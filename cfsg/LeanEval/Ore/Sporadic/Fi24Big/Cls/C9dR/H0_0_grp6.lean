module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_268
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_269
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_270
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_271
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_272
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_273
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_274
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_275
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_276
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_277
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_278
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_279

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g6 : ∀ p ∈ [(26175, 267), (26442, 276), (26718, 270), (26988, 272), (27260, 236), (27496, 1), (27497, 273), (27770, 232), (28002, 1), (28003, 274), (28277, 265), (28542, 118), (28660, 1), (28661, 185), (28846, 1), (28847, 272), (29119, 219), (29338, 1), (29339, 277), (29616, 269), (29885, 267), (30152, 175), (30327, 1), (30328, 135), (30463, 1), (30464, 268), (30732, 273), (31005, 274), (31279, 85), (31364, 1), (31365, 231), (31596, 1), (31597, 3), (31600, 1), (31601, 87), (31688, 1), (31689, 176), (31865, 1), (31866, 29), (31895, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c240
  · exact C9dR_h0_0_c241
  · exact C9dR_h0_0_c242
  · exact C9dR_h0_0_c243
  · exact C9dR_h0_0_c244
  · exact C9dR_h0_0_c245
  · exact C9dR_h0_0_c246
  · exact C9dR_h0_0_c247
  · exact C9dR_h0_0_c248
  · exact C9dR_h0_0_c249
  · exact C9dR_h0_0_c250
  · exact C9dR_h0_0_c251
  · exact C9dR_h0_0_c252
  · exact C9dR_h0_0_c253
  · exact C9dR_h0_0_c254
  · exact C9dR_h0_0_c255
  · exact C9dR_h0_0_c256
  · exact C9dR_h0_0_c257
  · exact C9dR_h0_0_c258
  · exact C9dR_h0_0_c259
  · exact C9dR_h0_0_c260
  · exact C9dR_h0_0_c261
  · exact C9dR_h0_0_c262
  · exact C9dR_h0_0_c263
  · exact C9dR_h0_0_c264
  · exact C9dR_h0_0_c265
  · exact C9dR_h0_0_c266
  · exact C9dR_h0_0_c267
  · exact C9dR_h0_0_c268
  · exact C9dR_h0_0_c269
  · exact C9dR_h0_0_c270
  · exact C9dR_h0_0_c271
  · exact C9dR_h0_0_c272
  · exact C9dR_h0_0_c273
  · exact C9dR_h0_0_c274
  · exact C9dR_h0_0_c275
  · exact C9dR_h0_0_c276
  · exact C9dR_h0_0_c277
  · exact C9dR_h0_0_c278
  · exact C9dR_h0_0_c279

end CFSG.LeanEval.Ore.Fi24S
