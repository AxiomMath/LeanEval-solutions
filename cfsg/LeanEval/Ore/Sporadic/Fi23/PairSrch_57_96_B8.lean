module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_512
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_513
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_514
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_515
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_516
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_517
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_518
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_519
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_520
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_521
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_522
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_523
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_524
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_525
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_526
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_527
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_528
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_529
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_530
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_531
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_532
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_533
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_534
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_535
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_536
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_537
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_538
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_539
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_540
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_541
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_542
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_543
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_544
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_545
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_546
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_547
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_548
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_549
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_550
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_551
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_552
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_553
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_554
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_555
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_556
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_557
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_558
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_559
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_560
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_561
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_562
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_563
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_564
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_565
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_566
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_567
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_568
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_569
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_570
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_571
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_572
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_573
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_574
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_575

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_8 : ∀ c, 512 ≤ c → c < 576 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_512
  · exact sc_57_96_513
  · exact sc_57_96_514
  · exact sc_57_96_515
  · exact sc_57_96_516
  · exact sc_57_96_517
  · exact sc_57_96_518
  · exact sc_57_96_519
  · exact sc_57_96_520
  · exact sc_57_96_521
  · exact sc_57_96_522
  · exact sc_57_96_523
  · exact sc_57_96_524
  · exact sc_57_96_525
  · exact sc_57_96_526
  · exact sc_57_96_527
  · exact sc_57_96_528
  · exact sc_57_96_529
  · exact sc_57_96_530
  · exact sc_57_96_531
  · exact sc_57_96_532
  · exact sc_57_96_533
  · exact sc_57_96_534
  · exact sc_57_96_535
  · exact sc_57_96_536
  · exact sc_57_96_537
  · exact sc_57_96_538
  · exact sc_57_96_539
  · exact sc_57_96_540
  · exact sc_57_96_541
  · exact sc_57_96_542
  · exact sc_57_96_543
  · exact sc_57_96_544
  · exact sc_57_96_545
  · exact sc_57_96_546
  · exact sc_57_96_547
  · exact sc_57_96_548
  · exact sc_57_96_549
  · exact sc_57_96_550
  · exact sc_57_96_551
  · exact sc_57_96_552
  · exact sc_57_96_553
  · exact sc_57_96_554
  · exact sc_57_96_555
  · exact sc_57_96_556
  · exact sc_57_96_557
  · exact sc_57_96_558
  · exact sc_57_96_559
  · exact sc_57_96_560
  · exact sc_57_96_561
  · exact sc_57_96_562
  · exact sc_57_96_563
  · exact sc_57_96_564
  · exact sc_57_96_565
  · exact sc_57_96_566
  · exact sc_57_96_567
  · exact sc_57_96_568
  · exact sc_57_96_569
  · exact sc_57_96_570
  · exact sc_57_96_571
  · exact sc_57_96_572
  · exact sc_57_96_573
  · exact sc_57_96_574
  · exact sc_57_96_575

end CFSG.LeanEval.Ore.Fi23S.Asm
