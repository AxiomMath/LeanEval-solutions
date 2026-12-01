module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_800
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_801
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_802
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_803
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_804
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_805
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_806
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_807
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_808
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_809
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_810
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_811
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_812
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_813
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_814
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_815
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_816
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_817
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_818
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_819
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L0_820

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lv0_g20 : ∀ j, 800 ≤ j → j < 821 → (((C39d_cfg.Ts 0 C39d_cfg.E.idC).drop (j * 374)).take 374).all (okT C39d_cfg (C39d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39d_lv0_c800
  · exact C39d_lv0_c801
  · exact C39d_lv0_c802
  · exact C39d_lv0_c803
  · exact C39d_lv0_c804
  · exact C39d_lv0_c805
  · exact C39d_lv0_c806
  · exact C39d_lv0_c807
  · exact C39d_lv0_c808
  · exact C39d_lv0_c809
  · exact C39d_lv0_c810
  · exact C39d_lv0_c811
  · exact C39d_lv0_c812
  · exact C39d_lv0_c813
  · exact C39d_lv0_c814
  · exact C39d_lv0_c815
  · exact C39d_lv0_c816
  · exact C39d_lv0_c817
  · exact C39d_lv0_c818
  · exact C39d_lv0_c819
  · exact C39d_lv0_c820

end CFSG.LeanEval.Ore.Fi24S
