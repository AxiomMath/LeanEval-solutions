module

public import LeanEval.Ore.Sporadic.M3B.FixData

/-!
# M3B: the matrix `aMat = ρ(aH0) = Y⁻¹ W Y W` has order 5 and a 4-dimensional fixed space
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7

/-- `ρ aH0 = Y^65 * wMat * Y * wMat` (`Y^66 = 1`) -/
@[expose] def aMat : Matrix (Fin 12) (Fin 12) (ZMod 3) := tbYMat ^ 65 * wMat * tbYMat * wMat

theorem tbYMat_pow65 : tbYMat ^ 65 * tbYMat = 1 := by decide +kernel

theorem aMat_pow5 : aMat ^ 5 = 1 := by decide +kernel

theorem aMat_ne_one : aMat ≠ 1 := by decide +kernel

theorem fixdim_a :
    Module.finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' (aMat - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)))) = 4 := by
  have hA : aMat = !![2, 2, 0, 0, 1, 1, 2, 2, 0, 2, 2, 1; 2, 2, 1, 1, 1, 1, 2, 0, 1, 0, 1, 1; 2, 0, 2, 2, 1, 2, 0, 0, 2, 1, 2, 0; 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1; 1, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 1; 0, 1, 1, 2, 2, 0, 1, 2, 1, 2, 2, 1; 2, 1, 1, 2, 0, 1, 2, 2, 2, 2, 1, 0; 1, 2, 0, 0, 0, 2, 0, 2, 2, 0, 1, 2; 1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0; 0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 1, 0; 2, 2, 0, 1, 1, 1, 2, 0, 1, 2, 2, 0; 0, 2, 0, 2, 2, 2, 1, 0, 1, 2, 1, 2] := by decide +kernel
  refine finrank_ker_of (k := 4) (r := 8) (by norm_num) _
    (!![0, 1, 1, 0; 1, 0, 2, 2; 1, 2, 2, 1; 2, 0, 2, 2; 0, 1, 0, 0; 1, 0, 1, 2; 0, 2, 1, 2; 0, 2, 1, 2; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) (!![0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0]) (!![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]) (!![0, 1, 1, 0, 1, 1, 0, 2; 1, 1, 0, 2, 1, 2, 2, 0; 1, 1, 1, 1, 2, 0, 0, 0; 1, 1, 0, 1, 2, 2, 1, 0; 1, 2, 1, 2, 0, 1, 1, 2; 1, 1, 0, 2, 2, 1, 0, 0; 2, 1, 1, 2, 0, 2, 1, 0; 1, 2, 1, 0, 2, 2, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]) ?_ ?_ ?_ <;> (try rw [hA]) <;> decide +kernel

end CFSG.LeanEval.Ore.M3B
