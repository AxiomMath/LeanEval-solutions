module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_640
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_641
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_642
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_643
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_644
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_645
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_646
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_647
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_648
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_649
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_650
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_651
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_652
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_653
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_654
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_655
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_656
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_657
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_658
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_659
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_660
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_661
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_662
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_663
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_664
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_665
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_666
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_667
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_668
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_669
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_670
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_671
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_672
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_673
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_674
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_675
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_676
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_677
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_678
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_679

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g16 : ∀ p ∈ [(67828, 1), (67829, 275), (68104, 271), (68375, 274), (68649, 272), (68921, 273), (69194, 275), (69469, 52), (69521, 1), (69522, 55), (69577, 1), (69578, 93), (69671, 1), (69672, 128), (69800, 1), (69801, 276), (70077, 271), (70348, 278), (70626, 272), (70898, 276), (71174, 273), (71447, 278), (71725, 273), (71998, 271), (72269, 274), (72543, 274), (72817, 273), (73090, 272), (73362, 273), (73635, 273), (73908, 276), (74184, 274), (74458, 274), (74732, 276), (75008, 273), (75281, 276), (75557, 270), (75827, 273), (76100, 269), (76369, 277)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c640
  · exact C9dR_h0_0_c641
  · exact C9dR_h0_0_c642
  · exact C9dR_h0_0_c643
  · exact C9dR_h0_0_c644
  · exact C9dR_h0_0_c645
  · exact C9dR_h0_0_c646
  · exact C9dR_h0_0_c647
  · exact C9dR_h0_0_c648
  · exact C9dR_h0_0_c649
  · exact C9dR_h0_0_c650
  · exact C9dR_h0_0_c651
  · exact C9dR_h0_0_c652
  · exact C9dR_h0_0_c653
  · exact C9dR_h0_0_c654
  · exact C9dR_h0_0_c655
  · exact C9dR_h0_0_c656
  · exact C9dR_h0_0_c657
  · exact C9dR_h0_0_c658
  · exact C9dR_h0_0_c659
  · exact C9dR_h0_0_c660
  · exact C9dR_h0_0_c661
  · exact C9dR_h0_0_c662
  · exact C9dR_h0_0_c663
  · exact C9dR_h0_0_c664
  · exact C9dR_h0_0_c665
  · exact C9dR_h0_0_c666
  · exact C9dR_h0_0_c667
  · exact C9dR_h0_0_c668
  · exact C9dR_h0_0_c669
  · exact C9dR_h0_0_c670
  · exact C9dR_h0_0_c671
  · exact C9dR_h0_0_c672
  · exact C9dR_h0_0_c673
  · exact C9dR_h0_0_c674
  · exact C9dR_h0_0_c675
  · exact C9dR_h0_0_c676
  · exact C9dR_h0_0_c677
  · exact C9dR_h0_0_c678
  · exact C9dR_h0_0_c679

end CFSG.LeanEval.Ore.Fi24S
