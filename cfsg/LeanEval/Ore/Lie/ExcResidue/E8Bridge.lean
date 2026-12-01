module

public import LeanEval.Ore.Lie.ExcResidue.E8CertData

/-!
# E8(4): bridge from the emitted word `wordS` to the matrix with base-4 rows

`twProdC GF4 7 wordS` is the matrix `bridgeMat` with rows `[16384, 32769, 32772, 49168, 16448, 49408,
33792, 36864]` (entry `j` of a row is `(row / 4^j) % 4`, codes `0, 1, ω, ω²`), the form used by the
covering pipeline (`Cover8GF4PCore`, fac0e429).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E8Data

@[expose] def bridgeG4 (n : ℕ) : GF4 :=
  match n with
  | 0 => GF4.z
  | 1 => GF4.o
  | 2 => GF4.w
  | _ => GF4.v

@[expose] def bridgeRows : List ℕ := [16384, 32769, 32772, 49168, 16448, 49408, 33792, 36864]

@[expose] def bridgeMat : Matrix (Fin 8) (Fin 8) GF4 :=
  Matrix.of fun i j => bridgeG4 ((bridgeRows.getD i 0 / 4 ^ (j : ℕ)) % 4)

theorem wordS_matrix :
    ((twProdC GF4 7 wordS : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4) :
      Matrix (Fin 8) (Fin 8) GF4) = bridgeMat := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.E8Data
