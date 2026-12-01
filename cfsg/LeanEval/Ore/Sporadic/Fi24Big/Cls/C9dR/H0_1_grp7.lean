module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g7 : ∀ p ∈ [(76629, 271), (76900, 272), (77172, 273), (77445, 267), (77712, 269), (77981, 273), (78254, 273), (78527, 274), (78801, 278), (79079, 271), (79350, 274), (79624, 275), (79899, 273), (80172, 276), (80448, 274), (80722, 278), (81000, 274), (81274, 277), (81551, 270), (81821, 274), (82095, 280), (82375, 277), (82652, 279), (82931, 278), (83209, 274), (83483, 278), (83761, 271), (84032, 279), (84311, 265), (84576, 278), (84854, 274), (85128, 270), (85398, 270), (85668, 266), (85934, 279), (86213, 273), (86486, 266), (86752, 270), (87022, 269), (87291, 264)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c280
  · exact C9dR_h0_1_c281
  · exact C9dR_h0_1_c282
  · exact C9dR_h0_1_c283
  · exact C9dR_h0_1_c284
  · exact C9dR_h0_1_c285
  · exact C9dR_h0_1_c286
  · exact C9dR_h0_1_c287
  · exact C9dR_h0_1_c288
  · exact C9dR_h0_1_c289
  · exact C9dR_h0_1_c290
  · exact C9dR_h0_1_c291
  · exact C9dR_h0_1_c292
  · exact C9dR_h0_1_c293
  · exact C9dR_h0_1_c294
  · exact C9dR_h0_1_c295
  · exact C9dR_h0_1_c296
  · exact C9dR_h0_1_c297
  · exact C9dR_h0_1_c298
  · exact C9dR_h0_1_c299
  · exact C9dR_h0_1_c300
  · exact C9dR_h0_1_c301
  · exact C9dR_h0_1_c302
  · exact C9dR_h0_1_c303
  · exact C9dR_h0_1_c304
  · exact C9dR_h0_1_c305
  · exact C9dR_h0_1_c306
  · exact C9dR_h0_1_c307
  · exact C9dR_h0_1_c308
  · exact C9dR_h0_1_c309
  · exact C9dR_h0_1_c310
  · exact C9dR_h0_1_c311
  · exact C9dR_h0_1_c312
  · exact C9dR_h0_1_c313
  · exact C9dR_h0_1_c314
  · exact C9dR_h0_1_c315
  · exact C9dR_h0_1_c316
  · exact C9dR_h0_1_c317
  · exact C9dR_h0_1_c318
  · exact C9dR_h0_1_c319

end CFSG.LeanEval.Ore.Fi24S
