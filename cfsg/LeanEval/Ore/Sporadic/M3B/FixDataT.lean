module

public import LeanEval.Ore.Sporadic.M3B.FixData

/-!
# M3B: the transpose of `wMat` also has a 4-dimensional fixed space (row vectors fixed by `wMat`)
-/

public section

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.M3B

theorem fixdim_wT :
    Module.finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' (wMat.transpose - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)))) = 4 := by
  have hW : wMat = !![2, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 2; 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 1, 1; 2, 1, 0, 0, 0, 1, 2, 1, 0, 2, 2, 1; 2, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 0; 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 0, 1; 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 0; 1, 1, 2, 0, 1, 0, 1, 1, 0, 0, 2, 2; 2, 2, 1, 2, 2, 2, 2, 0, 0, 0, 1, 2; 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0; 1, 0, 1, 2, 0, 2, 0, 0, 2, 2, 0, 0; 1, 2, 2, 2, 0, 1, 2, 1, 0, 1, 0, 0; 1, 1, 0, 0, 0, 1, 0, 0, 1, 2, 2, 1] := by decide +kernel
  refine finrank_ker_of (k := 4) (r := 8) (by norm_num) _
    (!![2, 2, 2, 0; 0, 0, 2, 0; 2, 1, 1, 0; 1, 1, 1, 2; 0, 1, 2, 0; 1, 0, 1, 2; 0, 2, 0, 1; 0, 1, 0, 2; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) (!![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]) (!![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]) (!![2, 0, 0, 0, 1, 1, 2, 0; 2, 0, 2, 0, 1, 1, 2, 2; 2, 1, 1, 1, 2, 0, 2, 2; 1, 1, 1, 1, 0, 2, 0, 2; 0, 0, 1, 2, 2, 0, 1, 2; 0, 0, 2, 1, 0, 1, 1, 2; 0, 1, 0, 1, 2, 1, 0, 1; 0, 2, 0, 2, 1, 2, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]) ?_ ?_ ?_ <;> (try rw [hW]) <;> decide +kernel

end CFSG.LeanEval.Ore.M3B
