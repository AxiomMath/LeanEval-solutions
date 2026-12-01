module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_800
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_801
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_802
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_803
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_804
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_805
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_806
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_807
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_808
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_809
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_810
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_811
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_812
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_813
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_814
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_815
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_816
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_817
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_818
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_819
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_820
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_821
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_822
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_823
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_824
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_825
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_826
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_827
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_828
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_829
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_830
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_831
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_832
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_833
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_834
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_835
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_836
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_837
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_838
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_839

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lv0_g20 : ∀ j, 800 ≤ j → j < 840 → (((C39c_cfg.Ts 0 C39c_cfg.E.idC).drop (j * 311)).take 311).all (okT C39c_cfg (C39c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39c_lv0_c800
  · exact C39c_lv0_c801
  · exact C39c_lv0_c802
  · exact C39c_lv0_c803
  · exact C39c_lv0_c804
  · exact C39c_lv0_c805
  · exact C39c_lv0_c806
  · exact C39c_lv0_c807
  · exact C39c_lv0_c808
  · exact C39c_lv0_c809
  · exact C39c_lv0_c810
  · exact C39c_lv0_c811
  · exact C39c_lv0_c812
  · exact C39c_lv0_c813
  · exact C39c_lv0_c814
  · exact C39c_lv0_c815
  · exact C39c_lv0_c816
  · exact C39c_lv0_c817
  · exact C39c_lv0_c818
  · exact C39c_lv0_c819
  · exact C39c_lv0_c820
  · exact C39c_lv0_c821
  · exact C39c_lv0_c822
  · exact C39c_lv0_c823
  · exact C39c_lv0_c824
  · exact C39c_lv0_c825
  · exact C39c_lv0_c826
  · exact C39c_lv0_c827
  · exact C39c_lv0_c828
  · exact C39c_lv0_c829
  · exact C39c_lv0_c830
  · exact C39c_lv0_c831
  · exact C39c_lv0_c832
  · exact C39c_lv0_c833
  · exact C39c_lv0_c834
  · exact C39c_lv0_c835
  · exact C39c_lv0_c836
  · exact C39c_lv0_c837
  · exact C39c_lv0_c838
  · exact C39c_lv0_c839

end CFSG.LeanEval.Ore.Fi24S
