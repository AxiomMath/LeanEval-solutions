module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g7 : ∀ p ∈ [(31896, 41), (31937, 1), (31938, 275), (32213, 86), (32299, 1), (32300, 123), (32423, 1), (32424, 6), (32430, 1), (32431, 51), (32482, 1), (32483, 75), (32558, 1), (32559, 77), (32636, 1), (32637, 7), (32644, 1), (32645, 47), (32692, 1), (32693, 4), (32697, 1), (32698, 3), (32701, 1), (32702, 269), (32971, 1), (32972, 275), (33247, 6), (33253, 1), (33254, 85), (33339, 1), (33340, 17), (33357, 1), (33358, 201), (33559, 1), (33560, 81), (33641, 1), (33642, 118), (33760, 1), (33761, 270), (34031, 276)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c280
  · exact C9dR_h0_0_c281
  · exact C9dR_h0_0_c282
  · exact C9dR_h0_0_c283
  · exact C9dR_h0_0_c284
  · exact C9dR_h0_0_c285
  · exact C9dR_h0_0_c286
  · exact C9dR_h0_0_c287
  · exact C9dR_h0_0_c288
  · exact C9dR_h0_0_c289
  · exact C9dR_h0_0_c290
  · exact C9dR_h0_0_c291
  · exact C9dR_h0_0_c292
  · exact C9dR_h0_0_c293
  · exact C9dR_h0_0_c294
  · exact C9dR_h0_0_c295
  · exact C9dR_h0_0_c296
  · exact C9dR_h0_0_c297
  · exact C9dR_h0_0_c298
  · exact C9dR_h0_0_c299
  · exact C9dR_h0_0_c300
  · exact C9dR_h0_0_c301
  · exact C9dR_h0_0_c302
  · exact C9dR_h0_0_c303
  · exact C9dR_h0_0_c304
  · exact C9dR_h0_0_c305
  · exact C9dR_h0_0_c306
  · exact C9dR_h0_0_c307
  · exact C9dR_h0_0_c308
  · exact C9dR_h0_0_c309
  · exact C9dR_h0_0_c310
  · exact C9dR_h0_0_c311
  · exact C9dR_h0_0_c312
  · exact C9dR_h0_0_c313
  · exact C9dR_h0_0_c314
  · exact C9dR_h0_0_c315
  · exact C9dR_h0_0_c316
  · exact C9dR_h0_0_c317
  · exact C9dR_h0_0_c318
  · exact C9dR_h0_0_c319

end CFSG.LeanEval.Ore.Fi24S
