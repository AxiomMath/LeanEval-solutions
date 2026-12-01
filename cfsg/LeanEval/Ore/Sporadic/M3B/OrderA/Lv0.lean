module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0C0
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0C1
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0C2
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0C3
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0C4

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def chunks0 : List (ℕ × ℕ × Option St) :=
  [(13104, X0_0, some S0_1),
   (13104, X0_1, some S0_2),
   (13104, X0_2, some S0_3),
   (13104, X0_3, some S0_4),
   (13103, X0_4, none)]

theorem sum0 : (chunks0.map (·.1)).sum = 65519 := by
  decide +kernel

theorem run0 : (runChunks 128 3 12 letM0 3 chunks0 (initSt 128 3 12 v0)).isSome = true := by
  unfold chunks0
  rw [runChunks_cons_some chunk0_0]
  rw [runChunks_cons_some chunk0_1]
  rw [runChunks_cons_some chunk0_2]
  rw [runChunks_cons_some chunk0_3]
  exact runChunks_last chunk0_4

end CFSG.LeanEval.Ore.M3B
