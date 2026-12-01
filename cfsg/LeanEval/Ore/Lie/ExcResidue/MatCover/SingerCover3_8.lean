module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_8.Main

/-!
# Singer coverage of `SL_8(3)`

`S8F3` is the companion matrix of `X⁸+X⁴+2X²+1 = (X⁴+X+2)(X⁴+2X+2)` (product of two distinct
irreducible quartics).  Every element of `SL_8(3)` (including `-1`) is a product of a conjugate of
`S8F3` and a conjugate of `S8F3^ε`, `ε = ±1`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Companion matrix of `X^8+X^4+2X^2+1` in `SL_8(3)`. -/
@[expose] def S8F3 : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3) := F3.Cover3_8.Sg

theorem singer_cover8_F3 (A : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * S8F3 * P⁻¹ * (Q * S8F3 ^ ε * Q⁻¹) :=
  F3.Cover3_8.singer_cover A

end CFSG.LeanEval.Ore.ExcResidue
