module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_880
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_881
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_882
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_883
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_884
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_885
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_886
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_887
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_888
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_889
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_890
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_891
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_892
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_893
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_894
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_895
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_896
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_897
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_898
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_899
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_900
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_901
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_902
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_903
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_904
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_905
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_906
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_907
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_908
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_909
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_910
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_911
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_912
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_913
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_914
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_915
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_916
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_917
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_918
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_919

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lv0_g22 : ∀ j, 880 ≤ j → j < 920 → (((C39c_cfg.Ts 0 C39c_cfg.E.idC).drop (j * 311)).take 311).all (okT C39c_cfg (C39c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39c_lv0_c880
  · exact C39c_lv0_c881
  · exact C39c_lv0_c882
  · exact C39c_lv0_c883
  · exact C39c_lv0_c884
  · exact C39c_lv0_c885
  · exact C39c_lv0_c886
  · exact C39c_lv0_c887
  · exact C39c_lv0_c888
  · exact C39c_lv0_c889
  · exact C39c_lv0_c890
  · exact C39c_lv0_c891
  · exact C39c_lv0_c892
  · exact C39c_lv0_c893
  · exact C39c_lv0_c894
  · exact C39c_lv0_c895
  · exact C39c_lv0_c896
  · exact C39c_lv0_c897
  · exact C39c_lv0_c898
  · exact C39c_lv0_c899
  · exact C39c_lv0_c900
  · exact C39c_lv0_c901
  · exact C39c_lv0_c902
  · exact C39c_lv0_c903
  · exact C39c_lv0_c904
  · exact C39c_lv0_c905
  · exact C39c_lv0_c906
  · exact C39c_lv0_c907
  · exact C39c_lv0_c908
  · exact C39c_lv0_c909
  · exact C39c_lv0_c910
  · exact C39c_lv0_c911
  · exact C39c_lv0_c912
  · exact C39c_lv0_c913
  · exact C39c_lv0_c914
  · exact C39c_lv0_c915
  · exact C39c_lv0_c916
  · exact C39c_lv0_c917
  · exact C39c_lv0_c918
  · exact C39c_lv0_c919

end CFSG.LeanEval.Ore.Fi24S
