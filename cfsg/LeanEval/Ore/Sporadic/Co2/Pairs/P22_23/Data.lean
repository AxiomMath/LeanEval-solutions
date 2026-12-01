module

public import LeanEval.Ore.Sporadic.Co2.Std.Facts
public import LeanEval.Ore.Sporadic.Co2.Cls.C22.Data
public import LeanEval.Ore.Sporadic.Co2.Cls.C23.Data

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.P22_23

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

@[expose] def gP : List ℕ → Bool := fun T =>
  refute DD.d Mt (evalWL DD C22.kdata.rw) (evalWL DD C23.kdata.rw) Std.cd0.bs Std.cd0.Ts 15 6 9 1
    (mmL T (idL DD)) (imgs Std.cd0.bs 1 (mmL T (idL DD)))

@[expose] def cuts : List ℕ := [0, 570, 1510, 1955, 2300]

end CFSG.LeanEval.Ore.Co2M.P22_23
