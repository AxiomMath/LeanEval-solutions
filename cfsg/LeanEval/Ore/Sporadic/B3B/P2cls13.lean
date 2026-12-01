module

public import LeanEval.Ore.Sporadic.B3B.P2N2

/-!
# B3B model: classification of the Sylow-2 table, chunk 13 of 16 (table entries [6656, 7168))
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem clsfchunk13 : (List.range 512).all (fun d => nclsCheck (6656 + d)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B.H3a
