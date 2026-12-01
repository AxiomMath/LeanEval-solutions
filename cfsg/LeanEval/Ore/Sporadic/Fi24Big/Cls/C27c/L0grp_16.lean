module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_640
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_641
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_642
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_643
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_644
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_645
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_646
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_647
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_648
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_649
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_650
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_651
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_652
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_653
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_654
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_655
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_656
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_657
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_658
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_659
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_660
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_661
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_662
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_663
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_664
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_665
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_666
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_667
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_668
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_669
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_670
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_671
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_672
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_673
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_674
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_675
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_676
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_677
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_678
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L0_679

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_lv0_g16 : ∀ j, 640 ≤ j → j < 680 → (((C27c_cfg.Ts 0 C27c_cfg.E.idC).drop (j * 187)).take 187).all (okT C27c_cfg (C27c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C27c_lv0_c640
  · exact C27c_lv0_c641
  · exact C27c_lv0_c642
  · exact C27c_lv0_c643
  · exact C27c_lv0_c644
  · exact C27c_lv0_c645
  · exact C27c_lv0_c646
  · exact C27c_lv0_c647
  · exact C27c_lv0_c648
  · exact C27c_lv0_c649
  · exact C27c_lv0_c650
  · exact C27c_lv0_c651
  · exact C27c_lv0_c652
  · exact C27c_lv0_c653
  · exact C27c_lv0_c654
  · exact C27c_lv0_c655
  · exact C27c_lv0_c656
  · exact C27c_lv0_c657
  · exact C27c_lv0_c658
  · exact C27c_lv0_c659
  · exact C27c_lv0_c660
  · exact C27c_lv0_c661
  · exact C27c_lv0_c662
  · exact C27c_lv0_c663
  · exact C27c_lv0_c664
  · exact C27c_lv0_c665
  · exact C27c_lv0_c666
  · exact C27c_lv0_c667
  · exact C27c_lv0_c668
  · exact C27c_lv0_c669
  · exact C27c_lv0_c670
  · exact C27c_lv0_c671
  · exact C27c_lv0_c672
  · exact C27c_lv0_c673
  · exact C27c_lv0_c674
  · exact C27c_lv0_c675
  · exact C27c_lv0_c676
  · exact C27c_lv0_c677
  · exact C27c_lv0_c678
  · exact C27c_lv0_c679

end CFSG.LeanEval.Ore.Fi24S
