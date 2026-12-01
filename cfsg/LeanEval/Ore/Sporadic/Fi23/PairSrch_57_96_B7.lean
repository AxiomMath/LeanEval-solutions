module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_448
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_449
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_450
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_451
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_452
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_453
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_454
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_455
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_456
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_457
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_458
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_459
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_460
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_461
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_462
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_463
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_464
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_465
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_466
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_467
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_468
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_469
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_470
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_471
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_472
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_473
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_474
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_475
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_476
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_477
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_478
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_479
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_480
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_481
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_482
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_483
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_484
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_485
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_486
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_487
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_488
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_489
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_490
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_491
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_492
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_493
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_494
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_495
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_496
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_497
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_498
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_499
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_500
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_501
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_502
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_503
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_504
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_505
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_506
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_507
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_508
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_509
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_510
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_511

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_7 : ∀ c, 448 ≤ c → c < 512 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_448
  · exact sc_57_96_449
  · exact sc_57_96_450
  · exact sc_57_96_451
  · exact sc_57_96_452
  · exact sc_57_96_453
  · exact sc_57_96_454
  · exact sc_57_96_455
  · exact sc_57_96_456
  · exact sc_57_96_457
  · exact sc_57_96_458
  · exact sc_57_96_459
  · exact sc_57_96_460
  · exact sc_57_96_461
  · exact sc_57_96_462
  · exact sc_57_96_463
  · exact sc_57_96_464
  · exact sc_57_96_465
  · exact sc_57_96_466
  · exact sc_57_96_467
  · exact sc_57_96_468
  · exact sc_57_96_469
  · exact sc_57_96_470
  · exact sc_57_96_471
  · exact sc_57_96_472
  · exact sc_57_96_473
  · exact sc_57_96_474
  · exact sc_57_96_475
  · exact sc_57_96_476
  · exact sc_57_96_477
  · exact sc_57_96_478
  · exact sc_57_96_479
  · exact sc_57_96_480
  · exact sc_57_96_481
  · exact sc_57_96_482
  · exact sc_57_96_483
  · exact sc_57_96_484
  · exact sc_57_96_485
  · exact sc_57_96_486
  · exact sc_57_96_487
  · exact sc_57_96_488
  · exact sc_57_96_489
  · exact sc_57_96_490
  · exact sc_57_96_491
  · exact sc_57_96_492
  · exact sc_57_96_493
  · exact sc_57_96_494
  · exact sc_57_96_495
  · exact sc_57_96_496
  · exact sc_57_96_497
  · exact sc_57_96_498
  · exact sc_57_96_499
  · exact sc_57_96_500
  · exact sc_57_96_501
  · exact sc_57_96_502
  · exact sc_57_96_503
  · exact sc_57_96_504
  · exact sc_57_96_505
  · exact sc_57_96_506
  · exact sc_57_96_507
  · exact sc_57_96_508
  · exact sc_57_96_509
  · exact sc_57_96_510
  · exact sc_57_96_511

end CFSG.LeanEval.Ore.Fi23S.Asm
