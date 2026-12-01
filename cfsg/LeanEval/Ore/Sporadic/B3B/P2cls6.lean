module

public import LeanEval.Ore.Sporadic.B3B.P2N2

/-!
# B3B model: classification of the Sylow-2 table, chunk 6 of 16 (table entries [3072, 3584))
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem clsfchunk6 : (List.range 512).all (fun d => nclsCheck (3072 + d)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B.H3a
