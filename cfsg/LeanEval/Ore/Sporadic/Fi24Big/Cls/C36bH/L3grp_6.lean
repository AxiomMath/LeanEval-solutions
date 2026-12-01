module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_240
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_241
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_242
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_243
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_244
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_245
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_246
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_247
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_248
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_249
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_250
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_251
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_252
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_253
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_254
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_255
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_256
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_257
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_258
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_259
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_260
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_261
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_262
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_263
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_264
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_265
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_266
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_267
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L3_268

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_g6 : ∀ j, 240 ≤ j → j < 269 → (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop (j * 347)).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C36bH_lv3_c240
  · exact C36bH_lv3_c241
  · exact C36bH_lv3_c242
  · exact C36bH_lv3_c243
  · exact C36bH_lv3_c244
  · exact C36bH_lv3_c245
  · exact C36bH_lv3_c246
  · exact C36bH_lv3_c247
  · exact C36bH_lv3_c248
  · exact C36bH_lv3_c249
  · exact C36bH_lv3_c250
  · exact C36bH_lv3_c251
  · exact C36bH_lv3_c252
  · exact C36bH_lv3_c253
  · exact C36bH_lv3_c254
  · exact C36bH_lv3_c255
  · exact C36bH_lv3_c256
  · exact C36bH_lv3_c257
  · exact C36bH_lv3_c258
  · exact C36bH_lv3_c259
  · exact C36bH_lv3_c260
  · exact C36bH_lv3_c261
  · exact C36bH_lv3_c262
  · exact C36bH_lv3_c263
  · exact C36bH_lv3_c264
  · exact C36bH_lv3_c265
  · exact C36bH_lv3_c266
  · exact C36bH_lv3_c267
  · exact C36bH_lv3_c268

end CFSG.LeanEval.Ore.Fi24S
