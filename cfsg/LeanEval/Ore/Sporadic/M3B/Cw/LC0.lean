module

public import LeanEval.Ore.Sporadic.M3B.Cw.LC0C0
public import LeanEval.Ore.Sporadic.M3B.Cw.LC0C1

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def chunksC0 : List (ℕ × ℕ × Option St) :=
  [(11519, XC0_0, some SC0_1),
   (11520, XC0_1, none)]

theorem sumC0 : (chunksC0.map (·.1)).sum = 23039 := by
  decide +kernel

theorem runC0 : (runChunks 128 3 12 letC0 2 chunksC0 (initSt 128 3 12 vC0)).isSome = true := by
  unfold chunksC0
  rw [runChunks_cons_some chunkC0_0]
  exact runChunks_last chunkC0_1

end CFSG.LeanEval.Ore.M3B
