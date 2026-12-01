module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_293
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_294
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_295
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_296
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_297
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_298
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_299
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_300
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_301
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_302
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_303
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_304
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_305
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L0_306

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18g_lv0_g7 : ∀ j, 280 ≤ j → j < 307 → (((C18g_cfg.Ts 0 C18g_cfg.E.idC).drop (j * 1002)).take 1002).all (okT C18g_cfg (C18g_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18g_lv0_c280
  · exact C18g_lv0_c281
  · exact C18g_lv0_c282
  · exact C18g_lv0_c283
  · exact C18g_lv0_c284
  · exact C18g_lv0_c285
  · exact C18g_lv0_c286
  · exact C18g_lv0_c287
  · exact C18g_lv0_c288
  · exact C18g_lv0_c289
  · exact C18g_lv0_c290
  · exact C18g_lv0_c291
  · exact C18g_lv0_c292
  · exact C18g_lv0_c293
  · exact C18g_lv0_c294
  · exact C18g_lv0_c295
  · exact C18g_lv0_c296
  · exact C18g_lv0_c297
  · exact C18g_lv0_c298
  · exact C18g_lv0_c299
  · exact C18g_lv0_c300
  · exact C18g_lv0_c301
  · exact C18g_lv0_c302
  · exact C18g_lv0_c303
  · exact C18g_lv0_c304
  · exact C18g_lv0_c305
  · exact C18g_lv0_c306

end CFSG.LeanEval.Ore.Fi24S
