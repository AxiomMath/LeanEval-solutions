module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g7 : ∀ p ∈ [(76569, 277), (76846, 273), (77119, 271), (77390, 274), (77664, 276), (77940, 275), (78215, 272), (78487, 276), (78763, 274), (79037, 270), (79307, 276), (79583, 273), (79856, 270), (80126, 271), (80397, 276), (80673, 276), (80949, 268), (81217, 273), (81490, 271), (81761, 274), (82035, 275), (82310, 276), (82586, 272), (82858, 274), (83132, 274), (83406, 277), (83683, 272), (83955, 277), (84232, 276), (84508, 275), (84783, 272), (85055, 278), (85333, 276), (85609, 274), (85883, 276), (86159, 277), (86436, 273), (86709, 272), (86981, 276), (87257, 275)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c280
  · exact C9dR_a3_c281
  · exact C9dR_a3_c282
  · exact C9dR_a3_c283
  · exact C9dR_a3_c284
  · exact C9dR_a3_c285
  · exact C9dR_a3_c286
  · exact C9dR_a3_c287
  · exact C9dR_a3_c288
  · exact C9dR_a3_c289
  · exact C9dR_a3_c290
  · exact C9dR_a3_c291
  · exact C9dR_a3_c292
  · exact C9dR_a3_c293
  · exact C9dR_a3_c294
  · exact C9dR_a3_c295
  · exact C9dR_a3_c296
  · exact C9dR_a3_c297
  · exact C9dR_a3_c298
  · exact C9dR_a3_c299
  · exact C9dR_a3_c300
  · exact C9dR_a3_c301
  · exact C9dR_a3_c302
  · exact C9dR_a3_c303
  · exact C9dR_a3_c304
  · exact C9dR_a3_c305
  · exact C9dR_a3_c306
  · exact C9dR_a3_c307
  · exact C9dR_a3_c308
  · exact C9dR_a3_c309
  · exact C9dR_a3_c310
  · exact C9dR_a3_c311
  · exact C9dR_a3_c312
  · exact C9dR_a3_c313
  · exact C9dR_a3_c314
  · exact C9dR_a3_c315
  · exact C9dR_a3_c316
  · exact C9dR_a3_c317
  · exact C9dR_a3_c318
  · exact C9dR_a3_c319

end CFSG.LeanEval.Ore.Fi24S
