module

public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n0
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n1
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n2
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n3
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n4
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n5
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n6
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n7
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n8
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n9
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n10
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.n11

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem thg_n0 : ∀ j, 0 ≤ j → j < 12 → rangeOK chkNodeT (j * 25000) (min ((j + 1) * 25000) 275264) = true := by
  intro j h1 h2
  interval_cases j
  · exact thc_n0
  · exact thc_n1
  · exact thc_n2
  · exact thc_n3
  · exact thc_n4
  · exact thc_n5
  · exact thc_n6
  · exact thc_n7
  · exact thc_n8
  · exact thc_n9
  · exact thc_n10
  · exact thc_n11

end CFSG.LeanEval.Ore.Fi24S
