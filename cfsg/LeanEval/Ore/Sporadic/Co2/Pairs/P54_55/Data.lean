module

public import LeanEval.Ore.Sporadic.Co2.Std.Facts
public import LeanEval.Ore.Sporadic.Co2.Cls.C54.Data
public import LeanEval.Ore.Sporadic.Co2.Cls.C55.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.P54_55

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

@[expose] def gP : List ℕ → Bool := fun T =>
  refute DD.d Mt (evalWL DD C54.kdata.rw) (evalWL DD C55.kdata.rw) Std.cd0.bs Std.cd0.Ts 14 6 9 1
    (mmL T (idL DD)) (imgs Std.cd0.bs 1 (mmL T (idL DD)))

@[expose] def cuts : List ℕ := [0, 2300]

end CFSG.LeanEval.Ore.Co2M.P54_55
