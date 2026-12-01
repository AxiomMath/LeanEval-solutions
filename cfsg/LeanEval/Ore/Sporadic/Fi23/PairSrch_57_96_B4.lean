module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_256
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_257
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_258
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_259
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_260
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_261
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_262
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_263
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_264
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_265
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_266
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_267
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_268
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_269
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_270
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_271
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_272
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_273
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_274
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_275
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_276
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_277
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_278
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_279
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_280
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_281
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_282
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_283
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_284
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_285
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_286
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_287
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_288
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_289
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_290
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_291
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_292
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_293
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_294
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_295
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_296
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_297
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_298
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_299
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_300
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_301
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_302
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_303
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_304
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_305
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_306
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_307
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_308
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_309
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_310
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_311
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_312
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_313
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_314
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_315
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_316
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_317
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_318
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_319

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_4 : ∀ c, 256 ≤ c → c < 320 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_256
  · exact sc_57_96_257
  · exact sc_57_96_258
  · exact sc_57_96_259
  · exact sc_57_96_260
  · exact sc_57_96_261
  · exact sc_57_96_262
  · exact sc_57_96_263
  · exact sc_57_96_264
  · exact sc_57_96_265
  · exact sc_57_96_266
  · exact sc_57_96_267
  · exact sc_57_96_268
  · exact sc_57_96_269
  · exact sc_57_96_270
  · exact sc_57_96_271
  · exact sc_57_96_272
  · exact sc_57_96_273
  · exact sc_57_96_274
  · exact sc_57_96_275
  · exact sc_57_96_276
  · exact sc_57_96_277
  · exact sc_57_96_278
  · exact sc_57_96_279
  · exact sc_57_96_280
  · exact sc_57_96_281
  · exact sc_57_96_282
  · exact sc_57_96_283
  · exact sc_57_96_284
  · exact sc_57_96_285
  · exact sc_57_96_286
  · exact sc_57_96_287
  · exact sc_57_96_288
  · exact sc_57_96_289
  · exact sc_57_96_290
  · exact sc_57_96_291
  · exact sc_57_96_292
  · exact sc_57_96_293
  · exact sc_57_96_294
  · exact sc_57_96_295
  · exact sc_57_96_296
  · exact sc_57_96_297
  · exact sc_57_96_298
  · exact sc_57_96_299
  · exact sc_57_96_300
  · exact sc_57_96_301
  · exact sc_57_96_302
  · exact sc_57_96_303
  · exact sc_57_96_304
  · exact sc_57_96_305
  · exact sc_57_96_306
  · exact sc_57_96_307
  · exact sc_57_96_308
  · exact sc_57_96_309
  · exact sc_57_96_310
  · exact sc_57_96_311
  · exact sc_57_96_312
  · exact sc_57_96_313
  · exact sc_57_96_314
  · exact sc_57_96_315
  · exact sc_57_96_316
  · exact sc_57_96_317
  · exact sc_57_96_318
  · exact sc_57_96_319

end CFSG.LeanEval.Ore.Fi23S.Asm
