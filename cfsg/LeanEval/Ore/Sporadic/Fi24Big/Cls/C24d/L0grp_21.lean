module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_840
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_841
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_842
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_843
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_844
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_845
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_846
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_847
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_848
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_849
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_850
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_851
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_852
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_853
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_854
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_855
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_856
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_857
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_858
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_859
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_860
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_861
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_862
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_863
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_864
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_865
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_866
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_867
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_868
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_869
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_870
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_871
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_872
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_873
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_874
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_875
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_876
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_877
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_878
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L0_879

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_g21 : ∀ j, 840 ≤ j → j < 880 → (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop (j * 154)).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24d_lv0_c840
  · exact C24d_lv0_c841
  · exact C24d_lv0_c842
  · exact C24d_lv0_c843
  · exact C24d_lv0_c844
  · exact C24d_lv0_c845
  · exact C24d_lv0_c846
  · exact C24d_lv0_c847
  · exact C24d_lv0_c848
  · exact C24d_lv0_c849
  · exact C24d_lv0_c850
  · exact C24d_lv0_c851
  · exact C24d_lv0_c852
  · exact C24d_lv0_c853
  · exact C24d_lv0_c854
  · exact C24d_lv0_c855
  · exact C24d_lv0_c856
  · exact C24d_lv0_c857
  · exact C24d_lv0_c858
  · exact C24d_lv0_c859
  · exact C24d_lv0_c860
  · exact C24d_lv0_c861
  · exact C24d_lv0_c862
  · exact C24d_lv0_c863
  · exact C24d_lv0_c864
  · exact C24d_lv0_c865
  · exact C24d_lv0_c866
  · exact C24d_lv0_c867
  · exact C24d_lv0_c868
  · exact C24d_lv0_c869
  · exact C24d_lv0_c870
  · exact C24d_lv0_c871
  · exact C24d_lv0_c872
  · exact C24d_lv0_c873
  · exact C24d_lv0_c874
  · exact C24d_lv0_c875
  · exact C24d_lv0_c876
  · exact C24d_lv0_c877
  · exact C24d_lv0_c878
  · exact C24d_lv0_c879

end CFSG.LeanEval.Ore.Fi24S
