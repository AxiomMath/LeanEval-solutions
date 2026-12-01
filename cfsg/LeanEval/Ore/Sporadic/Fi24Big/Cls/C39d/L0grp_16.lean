module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_640
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_641
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_642
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_643
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_644
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_645
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_646
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_647
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_648
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_649
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_650
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_651
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_652
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_653
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_654
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_655
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_656
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_657
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_658
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_659
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_660
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_661
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_662
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_663
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_664
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_665
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_666
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_667
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_668
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_669
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_670
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_671
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_672
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_673
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_674
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_675
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_676
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_677
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_678
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_679

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lv0_g16 : ∀ j, 640 ≤ j → j < 680 → (((C39d_cfg.Ts 0 C39d_cfg.E.idC).drop (j * 374)).take 374).all (okT C39d_cfg (C39d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39d_lv0_c640
  · exact C39d_lv0_c641
  · exact C39d_lv0_c642
  · exact C39d_lv0_c643
  · exact C39d_lv0_c644
  · exact C39d_lv0_c645
  · exact C39d_lv0_c646
  · exact C39d_lv0_c647
  · exact C39d_lv0_c648
  · exact C39d_lv0_c649
  · exact C39d_lv0_c650
  · exact C39d_lv0_c651
  · exact C39d_lv0_c652
  · exact C39d_lv0_c653
  · exact C39d_lv0_c654
  · exact C39d_lv0_c655
  · exact C39d_lv0_c656
  · exact C39d_lv0_c657
  · exact C39d_lv0_c658
  · exact C39d_lv0_c659
  · exact C39d_lv0_c660
  · exact C39d_lv0_c661
  · exact C39d_lv0_c662
  · exact C39d_lv0_c663
  · exact C39d_lv0_c664
  · exact C39d_lv0_c665
  · exact C39d_lv0_c666
  · exact C39d_lv0_c667
  · exact C39d_lv0_c668
  · exact C39d_lv0_c669
  · exact C39d_lv0_c670
  · exact C39d_lv0_c671
  · exact C39d_lv0_c672
  · exact C39d_lv0_c673
  · exact C39d_lv0_c674
  · exact C39d_lv0_c675
  · exact C39d_lv0_c676
  · exact C39d_lv0_c677
  · exact C39d_lv0_c678
  · exact C39d_lv0_c679

end CFSG.LeanEval.Ore.Fi24S
