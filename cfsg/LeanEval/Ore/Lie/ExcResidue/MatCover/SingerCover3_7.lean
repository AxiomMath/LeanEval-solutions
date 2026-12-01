module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_7.Main

/-!
# Singer coverage of `SL_7(3)`

`S7F3` is the companion matrix of `(X+1)·g₆ = X⁷+X⁶+X²+2` (`g₆ = X⁶+X+2` primitive).
Every element of `SL_7(3)` is a product of a conjugate of `S7F3` and a conjugate of `S7F3^ε`,
`ε = ±1`.  (The centre of `SL_7(3)` is trivial.)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Companion matrix of `X^7+X^6+X^2+2` in `SL_7(3)`. -/
@[expose] def S7F3 : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3) := F3.Cover3_7.Sg

theorem singer_cover7_F3 (A : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * S7F3 * P⁻¹ * (Q * S7F3 ^ ε * Q⁻¹) :=
  F3.Cover3_7.singer_cover A

end CFSG.LeanEval.Ore.ExcResidue
