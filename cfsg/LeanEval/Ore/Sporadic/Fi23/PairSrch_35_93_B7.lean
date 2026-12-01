module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_448
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_449
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_450
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_451
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_452
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_453
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_454
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_455
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_456
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_457
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_458
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_459
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_460
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_461
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_462
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_463
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_464
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_465
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_466
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_467
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_468
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_469
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_470
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_471
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_472
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_473
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_474
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_475
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_476
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_477
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_478
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_479
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_480
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_481
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_482
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_483
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_484
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_485
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_486
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_487
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_488
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_489
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_490
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_491
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_492
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_493
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_494
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_495
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_496
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_497
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_498
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_499
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_500
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_501
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_502
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_503
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_504
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_505
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_506
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_507
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_508
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_509
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_510
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_511

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_7 : ∀ c, 448 ≤ c → c < 512 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_448
  · exact sc_35_93_449
  · exact sc_35_93_450
  · exact sc_35_93_451
  · exact sc_35_93_452
  · exact sc_35_93_453
  · exact sc_35_93_454
  · exact sc_35_93_455
  · exact sc_35_93_456
  · exact sc_35_93_457
  · exact sc_35_93_458
  · exact sc_35_93_459
  · exact sc_35_93_460
  · exact sc_35_93_461
  · exact sc_35_93_462
  · exact sc_35_93_463
  · exact sc_35_93_464
  · exact sc_35_93_465
  · exact sc_35_93_466
  · exact sc_35_93_467
  · exact sc_35_93_468
  · exact sc_35_93_469
  · exact sc_35_93_470
  · exact sc_35_93_471
  · exact sc_35_93_472
  · exact sc_35_93_473
  · exact sc_35_93_474
  · exact sc_35_93_475
  · exact sc_35_93_476
  · exact sc_35_93_477
  · exact sc_35_93_478
  · exact sc_35_93_479
  · exact sc_35_93_480
  · exact sc_35_93_481
  · exact sc_35_93_482
  · exact sc_35_93_483
  · exact sc_35_93_484
  · exact sc_35_93_485
  · exact sc_35_93_486
  · exact sc_35_93_487
  · exact sc_35_93_488
  · exact sc_35_93_489
  · exact sc_35_93_490
  · exact sc_35_93_491
  · exact sc_35_93_492
  · exact sc_35_93_493
  · exact sc_35_93_494
  · exact sc_35_93_495
  · exact sc_35_93_496
  · exact sc_35_93_497
  · exact sc_35_93_498
  · exact sc_35_93_499
  · exact sc_35_93_500
  · exact sc_35_93_501
  · exact sc_35_93_502
  · exact sc_35_93_503
  · exact sc_35_93_504
  · exact sc_35_93_505
  · exact sc_35_93_506
  · exact sc_35_93_507
  · exact sc_35_93_508
  · exact sc_35_93_509
  · exact sc_35_93_510
  · exact sc_35_93_511

end CFSG.LeanEval.Ore.Fi23S.Asm
