module

public import LeanEval.Ore.Sporadic.Fi24Big.ThirdBool
public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.og0

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem tha_o : ∀ k < 306936, chkOutT k = true := by
  refine all_of_chunks chkOutT 35000 9 306936 (by norm_num) (by norm_num) ?_
  intro j hj
  have : (0 ≤ j ∧ j < 9) := by omega
  rcases this with h
  · exact thg_o0 j (by omega) (by omega)

end CFSG.LeanEval.Ore.Fi24S
