module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.S_306

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P84_85_scan_g7 : ∀ j, 280 ≤ j → j < 307 → (((P84_85_cfg.Ts 0 P84_85_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P84_85_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P84_85_scan_c280
  · exact P84_85_scan_c281
  · exact P84_85_scan_c282
  · exact P84_85_scan_c283
  · exact P84_85_scan_c284
  · exact P84_85_scan_c285
  · exact P84_85_scan_c286
  · exact P84_85_scan_c287
  · exact P84_85_scan_c288
  · exact P84_85_scan_c289
  · exact P84_85_scan_c290
  · exact P84_85_scan_c291
  · exact P84_85_scan_c292
  · exact P84_85_scan_c293
  · exact P84_85_scan_c294
  · exact P84_85_scan_c295
  · exact P84_85_scan_c296
  · exact P84_85_scan_c297
  · exact P84_85_scan_c298
  · exact P84_85_scan_c299
  · exact P84_85_scan_c300
  · exact P84_85_scan_c301
  · exact P84_85_scan_c302
  · exact P84_85_scan_c303
  · exact P84_85_scan_c304
  · exact P84_85_scan_c305
  · exact P84_85_scan_c306

end CFSG.LeanEval.Ore.Fi24S
