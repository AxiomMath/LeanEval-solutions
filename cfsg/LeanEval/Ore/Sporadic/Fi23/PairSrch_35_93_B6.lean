module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_384
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_385
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_386
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_387
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_388
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_389
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_390
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_391
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_392
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_393
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_394
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_395
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_396
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_397
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_398
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_399
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_400
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_401
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_402
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_403
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_404
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_405
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_406
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_407
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_408
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_409
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_410
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_411
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_412
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_413
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_414
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_415
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_416
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_417
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_418
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_419
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_420
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_421
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_422
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_423
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_424
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_425
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_426
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_427
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_428
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_429
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_430
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_431
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_432
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_433
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_434
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_435
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_436
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_437
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_438
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_439
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_440
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_441
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_442
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_443
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_444
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_445
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_446
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_447

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_6 : ∀ c, 384 ≤ c → c < 448 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_384
  · exact sc_35_93_385
  · exact sc_35_93_386
  · exact sc_35_93_387
  · exact sc_35_93_388
  · exact sc_35_93_389
  · exact sc_35_93_390
  · exact sc_35_93_391
  · exact sc_35_93_392
  · exact sc_35_93_393
  · exact sc_35_93_394
  · exact sc_35_93_395
  · exact sc_35_93_396
  · exact sc_35_93_397
  · exact sc_35_93_398
  · exact sc_35_93_399
  · exact sc_35_93_400
  · exact sc_35_93_401
  · exact sc_35_93_402
  · exact sc_35_93_403
  · exact sc_35_93_404
  · exact sc_35_93_405
  · exact sc_35_93_406
  · exact sc_35_93_407
  · exact sc_35_93_408
  · exact sc_35_93_409
  · exact sc_35_93_410
  · exact sc_35_93_411
  · exact sc_35_93_412
  · exact sc_35_93_413
  · exact sc_35_93_414
  · exact sc_35_93_415
  · exact sc_35_93_416
  · exact sc_35_93_417
  · exact sc_35_93_418
  · exact sc_35_93_419
  · exact sc_35_93_420
  · exact sc_35_93_421
  · exact sc_35_93_422
  · exact sc_35_93_423
  · exact sc_35_93_424
  · exact sc_35_93_425
  · exact sc_35_93_426
  · exact sc_35_93_427
  · exact sc_35_93_428
  · exact sc_35_93_429
  · exact sc_35_93_430
  · exact sc_35_93_431
  · exact sc_35_93_432
  · exact sc_35_93_433
  · exact sc_35_93_434
  · exact sc_35_93_435
  · exact sc_35_93_436
  · exact sc_35_93_437
  · exact sc_35_93_438
  · exact sc_35_93_439
  · exact sc_35_93_440
  · exact sc_35_93_441
  · exact sc_35_93_442
  · exact sc_35_93_443
  · exact sc_35_93_444
  · exact sc_35_93_445
  · exact sc_35_93_446
  · exact sc_35_93_447

end CFSG.LeanEval.Ore.Fi23S.Asm
