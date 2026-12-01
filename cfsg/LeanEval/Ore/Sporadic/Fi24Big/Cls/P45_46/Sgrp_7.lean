module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_306

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P45_46_scan_g7 : ∀ j, 280 ≤ j → j < 307 → (((P45_46_cfg.Ts 0 P45_46_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P45_46_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P45_46_scan_c280
  · exact P45_46_scan_c281
  · exact P45_46_scan_c282
  · exact P45_46_scan_c283
  · exact P45_46_scan_c284
  · exact P45_46_scan_c285
  · exact P45_46_scan_c286
  · exact P45_46_scan_c287
  · exact P45_46_scan_c288
  · exact P45_46_scan_c289
  · exact P45_46_scan_c290
  · exact P45_46_scan_c291
  · exact P45_46_scan_c292
  · exact P45_46_scan_c293
  · exact P45_46_scan_c294
  · exact P45_46_scan_c295
  · exact P45_46_scan_c296
  · exact P45_46_scan_c297
  · exact P45_46_scan_c298
  · exact P45_46_scan_c299
  · exact P45_46_scan_c300
  · exact P45_46_scan_c301
  · exact P45_46_scan_c302
  · exact P45_46_scan_c303
  · exact P45_46_scan_c304
  · exact P45_46_scan_c305
  · exact P45_46_scan_c306

end CFSG.LeanEval.Ore.Fi24S
