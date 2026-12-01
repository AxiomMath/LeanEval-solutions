module

public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f0
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f1
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f2
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f3
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f4
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f5
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.f6

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem thg_f0 : ∀ j, 0 ≤ j → j < 7 → rangeOK chkFixT (j * 50000) (min ((j + 1) * 50000) 306936) = true := by
  intro j h1 h2
  interval_cases j
  · exact thc_f0
  · exact thc_f1
  · exact thc_f2
  · exact thc_f3
  · exact thc_f4
  · exact thc_f5
  · exact thc_f6

end CFSG.LeanEval.Ore.Fi24S
