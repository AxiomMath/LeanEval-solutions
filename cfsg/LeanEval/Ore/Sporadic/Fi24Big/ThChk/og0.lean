module

public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o0
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o1
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o2
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o3
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o4
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o5
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o6
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o7
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.o8

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem thg_o0 : ∀ j, 0 ≤ j → j < 9 → rangeOK chkOutT (j * 35000) (min ((j + 1) * 35000) 306936) = true := by
  intro j h1 h2
  interval_cases j
  · exact thc_o0
  · exact thc_o1
  · exact thc_o2
  · exact thc_o3
  · exact thc_o4
  · exact thc_o5
  · exact thc_o6
  · exact thc_o7
  · exact thc_o8

end CFSG.LeanEval.Ore.Fi24S
