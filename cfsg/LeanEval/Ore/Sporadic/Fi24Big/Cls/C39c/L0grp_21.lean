module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_840
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_841
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_842
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_843
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_844
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_845
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_846
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_847
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_848
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_849
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_850
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_851
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_852
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_853
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_854
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_855
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_856
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_857
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_858
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_859
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_860
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_861
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_862
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_863
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_864
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_865
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_866
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_867
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_868
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_869
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_870
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_871
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_872
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_873
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_874
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_875
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_876
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_877
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_878
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L0_879

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lv0_g21 : ∀ j, 840 ≤ j → j < 880 → (((C39c_cfg.Ts 0 C39c_cfg.E.idC).drop (j * 311)).take 311).all (okT C39c_cfg (C39c_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C39c_lv0_c840
  · exact C39c_lv0_c841
  · exact C39c_lv0_c842
  · exact C39c_lv0_c843
  · exact C39c_lv0_c844
  · exact C39c_lv0_c845
  · exact C39c_lv0_c846
  · exact C39c_lv0_c847
  · exact C39c_lv0_c848
  · exact C39c_lv0_c849
  · exact C39c_lv0_c850
  · exact C39c_lv0_c851
  · exact C39c_lv0_c852
  · exact C39c_lv0_c853
  · exact C39c_lv0_c854
  · exact C39c_lv0_c855
  · exact C39c_lv0_c856
  · exact C39c_lv0_c857
  · exact C39c_lv0_c858
  · exact C39c_lv0_c859
  · exact C39c_lv0_c860
  · exact C39c_lv0_c861
  · exact C39c_lv0_c862
  · exact C39c_lv0_c863
  · exact C39c_lv0_c864
  · exact C39c_lv0_c865
  · exact C39c_lv0_c866
  · exact C39c_lv0_c867
  · exact C39c_lv0_c868
  · exact C39c_lv0_c869
  · exact C39c_lv0_c870
  · exact C39c_lv0_c871
  · exact C39c_lv0_c872
  · exact C39c_lv0_c873
  · exact C39c_lv0_c874
  · exact C39c_lv0_c875
  · exact C39c_lv0_c876
  · exact C39c_lv0_c877
  · exact C39c_lv0_c878
  · exact C39c_lv0_c879

end CFSG.LeanEval.Ore.Fi24S
