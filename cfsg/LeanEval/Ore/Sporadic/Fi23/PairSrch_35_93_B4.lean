module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_256
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_257
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_258
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_259
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_260
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_261
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_262
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_263
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_264
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_265
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_266
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_267
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_268
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_269
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_270
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_271
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_272
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_273
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_274
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_275
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_276
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_277
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_278
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_279
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_280
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_281
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_282
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_283
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_284
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_285
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_286
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_287
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_288
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_289
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_290
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_291
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_292
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_293
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_294
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_295
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_296
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_297
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_298
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_299
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_300
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_301
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_302
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_303
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_304
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_305
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_306
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_307
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_308
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_309
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_310
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_311
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_312
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_313
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_314
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_315
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_316
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_317
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_318
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_319

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_4 : ∀ c, 256 ≤ c → c < 320 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_256
  · exact sc_35_93_257
  · exact sc_35_93_258
  · exact sc_35_93_259
  · exact sc_35_93_260
  · exact sc_35_93_261
  · exact sc_35_93_262
  · exact sc_35_93_263
  · exact sc_35_93_264
  · exact sc_35_93_265
  · exact sc_35_93_266
  · exact sc_35_93_267
  · exact sc_35_93_268
  · exact sc_35_93_269
  · exact sc_35_93_270
  · exact sc_35_93_271
  · exact sc_35_93_272
  · exact sc_35_93_273
  · exact sc_35_93_274
  · exact sc_35_93_275
  · exact sc_35_93_276
  · exact sc_35_93_277
  · exact sc_35_93_278
  · exact sc_35_93_279
  · exact sc_35_93_280
  · exact sc_35_93_281
  · exact sc_35_93_282
  · exact sc_35_93_283
  · exact sc_35_93_284
  · exact sc_35_93_285
  · exact sc_35_93_286
  · exact sc_35_93_287
  · exact sc_35_93_288
  · exact sc_35_93_289
  · exact sc_35_93_290
  · exact sc_35_93_291
  · exact sc_35_93_292
  · exact sc_35_93_293
  · exact sc_35_93_294
  · exact sc_35_93_295
  · exact sc_35_93_296
  · exact sc_35_93_297
  · exact sc_35_93_298
  · exact sc_35_93_299
  · exact sc_35_93_300
  · exact sc_35_93_301
  · exact sc_35_93_302
  · exact sc_35_93_303
  · exact sc_35_93_304
  · exact sc_35_93_305
  · exact sc_35_93_306
  · exact sc_35_93_307
  · exact sc_35_93_308
  · exact sc_35_93_309
  · exact sc_35_93_310
  · exact sc_35_93_311
  · exact sc_35_93_312
  · exact sc_35_93_313
  · exact sc_35_93_314
  · exact sc_35_93_315
  · exact sc_35_93_316
  · exact sc_35_93_317
  · exact sc_35_93_318
  · exact sc_35_93_319

end CFSG.LeanEval.Ore.Fi23S.Asm
