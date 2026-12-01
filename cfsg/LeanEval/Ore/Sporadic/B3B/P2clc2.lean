module

public import LeanEval.Ore.Sporadic.B3B.P2clDef

/-!
# B3B model: closure of the Sylow-2 table under the generators, chunk 2 of 16 (table entries [1024, 1536))
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem clchunk2 : (List.range 512).all (fun d => clOK (1024 + d)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B.H3a
