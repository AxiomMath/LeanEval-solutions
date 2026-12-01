module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_840
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_841
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_842
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_843
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_844
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_845
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_846
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_847
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_848
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_849
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_850
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_851
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_852
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_853
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_854
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_855
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_856
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_857
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_858
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_859
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_860
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_861
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42b.L0_862

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42b_lv0_g21 : ∀ j, 840 ≤ j → j < 863 → (((C42b_cfg.Ts 0 C42b_cfg.E.idC).drop (j * 356)).take 356).all (okT C42b_cfg (C42b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C42b_lv0_c840
  · exact C42b_lv0_c841
  · exact C42b_lv0_c842
  · exact C42b_lv0_c843
  · exact C42b_lv0_c844
  · exact C42b_lv0_c845
  · exact C42b_lv0_c846
  · exact C42b_lv0_c847
  · exact C42b_lv0_c848
  · exact C42b_lv0_c849
  · exact C42b_lv0_c850
  · exact C42b_lv0_c851
  · exact C42b_lv0_c852
  · exact C42b_lv0_c853
  · exact C42b_lv0_c854
  · exact C42b_lv0_c855
  · exact C42b_lv0_c856
  · exact C42b_lv0_c857
  · exact C42b_lv0_c858
  · exact C42b_lv0_c859
  · exact C42b_lv0_c860
  · exact C42b_lv0_c861
  · exact C42b_lv0_c862

end CFSG.LeanEval.Ore.Fi24S
