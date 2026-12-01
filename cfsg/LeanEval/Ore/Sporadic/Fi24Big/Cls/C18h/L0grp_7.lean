module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_280
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_281
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_282
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_283
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_284
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_285
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_286
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_287
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_288
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_289
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_290
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_291
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_292
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_293

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lv0_g7 : ∀ j, 280 ≤ j → j < 294 → (((C18h_cfg.Ts 0 C18h_cfg.E.idC).drop (j * 1047)).take 1047).all (okT C18h_cfg (C18h_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18h_lv0_c280
  · exact C18h_lv0_c281
  · exact C18h_lv0_c282
  · exact C18h_lv0_c283
  · exact C18h_lv0_c284
  · exact C18h_lv0_c285
  · exact C18h_lv0_c286
  · exact C18h_lv0_c287
  · exact C18h_lv0_c288
  · exact C18h_lv0_c289
  · exact C18h_lv0_c290
  · exact C18h_lv0_c291
  · exact C18h_lv0_c292
  · exact C18h_lv0_c293

end CFSG.LeanEval.Ore.Fi24S
