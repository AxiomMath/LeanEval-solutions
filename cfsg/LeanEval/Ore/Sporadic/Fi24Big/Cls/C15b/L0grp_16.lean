module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_640
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_641
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_642
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_643
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_644
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_645
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_646
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_647
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_648
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_649
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_650
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_651
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_652
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_653
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_654
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_655
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_656
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_657
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_658
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_659
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_660
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_661
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_662
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_663
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_664
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_665
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_666
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_667
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_668
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_669
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_670
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_671
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_672
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_673
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_674
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_675
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_676
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_677
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_678
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_679

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lv0_g16 : ∀ j, 640 ≤ j → j < 680 → (((C15b_cfg.Ts 0 C15b_cfg.E.idC).drop (j * 411)).take 411).all (okT C15b_cfg (C15b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C15b_lv0_c640
  · exact C15b_lv0_c641
  · exact C15b_lv0_c642
  · exact C15b_lv0_c643
  · exact C15b_lv0_c644
  · exact C15b_lv0_c645
  · exact C15b_lv0_c646
  · exact C15b_lv0_c647
  · exact C15b_lv0_c648
  · exact C15b_lv0_c649
  · exact C15b_lv0_c650
  · exact C15b_lv0_c651
  · exact C15b_lv0_c652
  · exact C15b_lv0_c653
  · exact C15b_lv0_c654
  · exact C15b_lv0_c655
  · exact C15b_lv0_c656
  · exact C15b_lv0_c657
  · exact C15b_lv0_c658
  · exact C15b_lv0_c659
  · exact C15b_lv0_c660
  · exact C15b_lv0_c661
  · exact C15b_lv0_c662
  · exact C15b_lv0_c663
  · exact C15b_lv0_c664
  · exact C15b_lv0_c665
  · exact C15b_lv0_c666
  · exact C15b_lv0_c667
  · exact C15b_lv0_c668
  · exact C15b_lv0_c669
  · exact C15b_lv0_c670
  · exact C15b_lv0_c671
  · exact C15b_lv0_c672
  · exact C15b_lv0_c673
  · exact C15b_lv0_c674
  · exact C15b_lv0_c675
  · exact C15b_lv0_c676
  · exact C15b_lv0_c677
  · exact C15b_lv0_c678
  · exact C15b_lv0_c679

end CFSG.LeanEval.Ore.Fi24S
