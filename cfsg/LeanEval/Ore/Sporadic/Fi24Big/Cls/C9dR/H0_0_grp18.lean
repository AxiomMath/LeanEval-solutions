module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_720
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_721
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_722
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_723
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_724
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_725
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_726
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_727
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_728
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_729
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_730
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_731
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_732
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_733
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_734
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_735
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_736
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_737
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_738
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_739
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_740

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g18 : ∀ p ∈ [(87566, 278), (87844, 267), (88111, 278), (88389, 259), (88648, 274), (88922, 275), (89197, 271), (89468, 277), (89745, 273), (90018, 278), (90296, 276), (90572, 271), (90843, 273), (91116, 273), (91389, 272), (91661, 274), (91935, 275), (92210, 280), (92490, 278), (92768, 273), (93041, 271)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c720
  · exact C9dR_h0_0_c721
  · exact C9dR_h0_0_c722
  · exact C9dR_h0_0_c723
  · exact C9dR_h0_0_c724
  · exact C9dR_h0_0_c725
  · exact C9dR_h0_0_c726
  · exact C9dR_h0_0_c727
  · exact C9dR_h0_0_c728
  · exact C9dR_h0_0_c729
  · exact C9dR_h0_0_c730
  · exact C9dR_h0_0_c731
  · exact C9dR_h0_0_c732
  · exact C9dR_h0_0_c733
  · exact C9dR_h0_0_c734
  · exact C9dR_h0_0_c735
  · exact C9dR_h0_0_c736
  · exact C9dR_h0_0_c737
  · exact C9dR_h0_0_c738
  · exact C9dR_h0_0_c739
  · exact C9dR_h0_0_c740

end CFSG.LeanEval.Ore.Fi24S
