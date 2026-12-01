module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_321
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_322
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_323
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_324
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_325
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_326
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_327
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_328
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_330
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_331
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_332
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_333
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_334
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_336
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_337
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_338
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_339
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_340
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_341
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_342
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_343
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_344
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_345
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_346
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_347
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_348
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_349
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_350
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_351
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_352
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_353
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_354
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_355
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_356
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_357
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_358
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_359

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g8 : ∀ p ∈ [(34307, 58), (34365, 1), (34366, 267), (34633, 110), (34743, 1), (34744, 35), (34779, 1), (34780, 25), (34805, 1), (34806, 268), (35074, 23), (35097, 1), (35098, 277), (35375, 64), (35439, 1), (35440, 134), (35574, 1), (35575, 155), (35730, 1), (35731, 87), (35818, 1), (35819, 273), (36092, 15), (36107, 1), (36108, 134), (36242, 1), (36243, 74), (36317, 1), (36318, 22), (36340, 1), (36341, 24), (36365, 1), (36366, 276), (36642, 58), (36700, 1), (36701, 63), (36764, 1), (36765, 117), (36882, 1), (36883, 5)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c320
  · exact C9dR_h0_0_c321
  · exact C9dR_h0_0_c322
  · exact C9dR_h0_0_c323
  · exact C9dR_h0_0_c324
  · exact C9dR_h0_0_c325
  · exact C9dR_h0_0_c326
  · exact C9dR_h0_0_c327
  · exact C9dR_h0_0_c328
  · exact C9dR_h0_0_c329
  · exact C9dR_h0_0_c330
  · exact C9dR_h0_0_c331
  · exact C9dR_h0_0_c332
  · exact C9dR_h0_0_c333
  · exact C9dR_h0_0_c334
  · exact C9dR_h0_0_c335
  · exact C9dR_h0_0_c336
  · exact C9dR_h0_0_c337
  · exact C9dR_h0_0_c338
  · exact C9dR_h0_0_c339
  · exact C9dR_h0_0_c340
  · exact C9dR_h0_0_c341
  · exact C9dR_h0_0_c342
  · exact C9dR_h0_0_c343
  · exact C9dR_h0_0_c344
  · exact C9dR_h0_0_c345
  · exact C9dR_h0_0_c346
  · exact C9dR_h0_0_c347
  · exact C9dR_h0_0_c348
  · exact C9dR_h0_0_c349
  · exact C9dR_h0_0_c350
  · exact C9dR_h0_0_c351
  · exact C9dR_h0_0_c352
  · exact C9dR_h0_0_c353
  · exact C9dR_h0_0_c354
  · exact C9dR_h0_0_c355
  · exact C9dR_h0_0_c356
  · exact C9dR_h0_0_c357
  · exact C9dR_h0_0_c358
  · exact C9dR_h0_0_c359

end CFSG.LeanEval.Ore.Fi24S
