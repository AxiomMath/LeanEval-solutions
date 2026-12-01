module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover7.Final
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8.Final

/-!
# Singer coverage of `SL_7(2)` and `SL_8(2)`

`S7` (resp. `S8`) is the companion matrix of `X^7+X+1` (resp. `X^8+X^4+X^3+X^2+1`), as an
element of `SL_n(2)`.  Every element of `SL_n(2)` is a product of a conjugate of `S` and a
conjugate of `S^ε`, `ε = ±1`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

lemma S7_mul : bitMat 7 Cover7.S * bitMat 7 Cover7.Si = 1 := by decide +kernel
lemma S7_mul' : bitMat 7 Cover7.Si * bitMat 7 Cover7.S = 1 := by decide +kernel
lemma S8_mul : bitMat 8 Cover8.S * bitMat 8 Cover8.Si = 1 := by decide +kernel
lemma S8_mul' : bitMat 8 Cover8.Si * bitMat 8 Cover8.S = 1 := by decide +kernel

/-- Companion matrix of `X^7 + X + 1` in `SL_7(2)`. -/
@[expose] def S7 : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2) := slOfInv _ _ S7_mul S7_mul'
/-- Companion matrix of `X^8 + X^4 + X^3 + X^2 + 1` in `SL_8(2)`. -/
@[expose] def S8 : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2) := slOfInv _ _ S8_mul S8_mul'

theorem singer_cover7 (A : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * S7 * P⁻¹ * (Q * S7 ^ ε * Q⁻¹) :=
  cover_generic (by norm_num) _ _ S7_mul S7_mul' Cover7.sound A

theorem singer_cover8 (A : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * S8 * P⁻¹ * (Q * S8 ^ ε * Q⁻¹) :=
  cover_generic (by norm_num) _ _ S8_mul S8_mul' Cover8.sound A

end CFSG.LeanEval.Ore.ExcResidue
