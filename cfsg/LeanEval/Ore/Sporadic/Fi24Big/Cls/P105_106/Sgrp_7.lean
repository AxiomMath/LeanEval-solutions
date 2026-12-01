module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_306
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_307
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_308
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_309
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_310
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_311
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_312
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_313
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_314
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_315
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_316
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_317
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_318
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.S_319

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P105_106_scan_g7 : ∀ j, 280 ≤ j → j < 320 → (((P105_106_cfg.Ts 0 P105_106_cfg.E.idC).drop (j * 600)).take 600).all (okP P105_106_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P105_106_scan_c280
  · exact P105_106_scan_c281
  · exact P105_106_scan_c282
  · exact P105_106_scan_c283
  · exact P105_106_scan_c284
  · exact P105_106_scan_c285
  · exact P105_106_scan_c286
  · exact P105_106_scan_c287
  · exact P105_106_scan_c288
  · exact P105_106_scan_c289
  · exact P105_106_scan_c290
  · exact P105_106_scan_c291
  · exact P105_106_scan_c292
  · exact P105_106_scan_c293
  · exact P105_106_scan_c294
  · exact P105_106_scan_c295
  · exact P105_106_scan_c296
  · exact P105_106_scan_c297
  · exact P105_106_scan_c298
  · exact P105_106_scan_c299
  · exact P105_106_scan_c300
  · exact P105_106_scan_c301
  · exact P105_106_scan_c302
  · exact P105_106_scan_c303
  · exact P105_106_scan_c304
  · exact P105_106_scan_c305
  · exact P105_106_scan_c306
  · exact P105_106_scan_c307
  · exact P105_106_scan_c308
  · exact P105_106_scan_c309
  · exact P105_106_scan_c310
  · exact P105_106_scan_c311
  · exact P105_106_scan_c312
  · exact P105_106_scan_c313
  · exact P105_106_scan_c314
  · exact P105_106_scan_c315
  · exact P105_106_scan_c316
  · exact P105_106_scan_c317
  · exact P105_106_scan_c318
  · exact P105_106_scan_c319

end CFSG.LeanEval.Ore.Fi24S
