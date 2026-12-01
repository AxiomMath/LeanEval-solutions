module

public import LeanEval.Ore.Sporadic.Fi24Big.ThirdBool
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.ng0

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem tha_n : ∀ k < 275264, chkNodeT k = true := by
  refine all_of_chunks chkNodeT 25000 12 275264 (by norm_num) (by norm_num) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 12) := by omega
  rcases this with h
  · exact thg_n0 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
