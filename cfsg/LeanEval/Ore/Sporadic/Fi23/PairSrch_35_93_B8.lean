module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_512
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_513
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_514
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_515
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_516
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_517
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_518
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_519
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_520
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_521
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_522
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_523
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_524
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_525
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_526
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_527
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_528
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_529
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_530
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_531
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_532
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_533
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_534
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_535
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_536
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_537
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_538
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_539
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_540
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_541
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_542
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_543
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_544
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_545
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_546
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_547
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_548
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_549
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_550
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_551
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_552
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_553
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_554
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_555
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_556
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_557
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_558
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_559
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_560
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_561
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_562
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_563
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_564
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_565
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_566
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_567
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_568
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_569
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_570
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_571
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_572
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_573
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_574
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_575

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_8 : ∀ c, 512 ≤ c → c < 576 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_512
  · exact sc_35_93_513
  · exact sc_35_93_514
  · exact sc_35_93_515
  · exact sc_35_93_516
  · exact sc_35_93_517
  · exact sc_35_93_518
  · exact sc_35_93_519
  · exact sc_35_93_520
  · exact sc_35_93_521
  · exact sc_35_93_522
  · exact sc_35_93_523
  · exact sc_35_93_524
  · exact sc_35_93_525
  · exact sc_35_93_526
  · exact sc_35_93_527
  · exact sc_35_93_528
  · exact sc_35_93_529
  · exact sc_35_93_530
  · exact sc_35_93_531
  · exact sc_35_93_532
  · exact sc_35_93_533
  · exact sc_35_93_534
  · exact sc_35_93_535
  · exact sc_35_93_536
  · exact sc_35_93_537
  · exact sc_35_93_538
  · exact sc_35_93_539
  · exact sc_35_93_540
  · exact sc_35_93_541
  · exact sc_35_93_542
  · exact sc_35_93_543
  · exact sc_35_93_544
  · exact sc_35_93_545
  · exact sc_35_93_546
  · exact sc_35_93_547
  · exact sc_35_93_548
  · exact sc_35_93_549
  · exact sc_35_93_550
  · exact sc_35_93_551
  · exact sc_35_93_552
  · exact sc_35_93_553
  · exact sc_35_93_554
  · exact sc_35_93_555
  · exact sc_35_93_556
  · exact sc_35_93_557
  · exact sc_35_93_558
  · exact sc_35_93_559
  · exact sc_35_93_560
  · exact sc_35_93_561
  · exact sc_35_93_562
  · exact sc_35_93_563
  · exact sc_35_93_564
  · exact sc_35_93_565
  · exact sc_35_93_566
  · exact sc_35_93_567
  · exact sc_35_93_568
  · exact sc_35_93_569
  · exact sc_35_93_570
  · exact sc_35_93_571
  · exact sc_35_93_572
  · exact sc_35_93_573
  · exact sc_35_93_574
  · exact sc_35_93_575

end CFSG.LeanEval.Ore.Fi23S.Asm
