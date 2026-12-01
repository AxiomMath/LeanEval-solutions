module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1840
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1841
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1842
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1843
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1844
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1845
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1846
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1847
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1848
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L0_1849

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_g46 : ∀ j, 1840 ≤ j → j < 1850 → (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop (j * 166)).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29a_lv0_c1840
  · exact C29a_lv0_c1841
  · exact C29a_lv0_c1842
  · exact C29a_lv0_c1843
  · exact C29a_lv0_c1844
  · exact C29a_lv0_c1845
  · exact C29a_lv0_c1846
  · exact C29a_lv0_c1847
  · exact C29a_lv0_c1848
  · exact C29a_lv0_c1849

end CFSG.LeanEval.Ore.Fi24S
