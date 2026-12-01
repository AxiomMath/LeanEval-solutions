module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_384
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_385
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_386
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_387
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_388
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_389
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_390
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_391
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_392
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_393
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_394
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_395
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_396
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_397
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_398
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_399
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_400
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_401
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_402
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_403
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_404
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_405
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_406
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_407
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_408
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_409
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_410
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_411
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_412
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_413
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_414
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_415
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_416
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_417
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_418
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_419
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_420
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_421
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_422
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_423
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_424
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_425
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_426
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_427
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_428
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_429
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_430
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_431
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_432
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_433
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_434
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_435
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_436
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_437
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_438
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_439
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_440
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_441
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_442
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_443
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_444
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_445
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_446
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_447

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_6 : ∀ c, 384 ≤ c → c < 448 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_384
  · exact sc_57_96_385
  · exact sc_57_96_386
  · exact sc_57_96_387
  · exact sc_57_96_388
  · exact sc_57_96_389
  · exact sc_57_96_390
  · exact sc_57_96_391
  · exact sc_57_96_392
  · exact sc_57_96_393
  · exact sc_57_96_394
  · exact sc_57_96_395
  · exact sc_57_96_396
  · exact sc_57_96_397
  · exact sc_57_96_398
  · exact sc_57_96_399
  · exact sc_57_96_400
  · exact sc_57_96_401
  · exact sc_57_96_402
  · exact sc_57_96_403
  · exact sc_57_96_404
  · exact sc_57_96_405
  · exact sc_57_96_406
  · exact sc_57_96_407
  · exact sc_57_96_408
  · exact sc_57_96_409
  · exact sc_57_96_410
  · exact sc_57_96_411
  · exact sc_57_96_412
  · exact sc_57_96_413
  · exact sc_57_96_414
  · exact sc_57_96_415
  · exact sc_57_96_416
  · exact sc_57_96_417
  · exact sc_57_96_418
  · exact sc_57_96_419
  · exact sc_57_96_420
  · exact sc_57_96_421
  · exact sc_57_96_422
  · exact sc_57_96_423
  · exact sc_57_96_424
  · exact sc_57_96_425
  · exact sc_57_96_426
  · exact sc_57_96_427
  · exact sc_57_96_428
  · exact sc_57_96_429
  · exact sc_57_96_430
  · exact sc_57_96_431
  · exact sc_57_96_432
  · exact sc_57_96_433
  · exact sc_57_96_434
  · exact sc_57_96_435
  · exact sc_57_96_436
  · exact sc_57_96_437
  · exact sc_57_96_438
  · exact sc_57_96_439
  · exact sc_57_96_440
  · exact sc_57_96_441
  · exact sc_57_96_442
  · exact sc_57_96_443
  · exact sc_57_96_444
  · exact sc_57_96_445
  · exact sc_57_96_446
  · exact sc_57_96_447

end CFSG.LeanEval.Ore.Fi23S.Asm
