module

public import LeanEval.Ore.Lie.ExcResidue.ThreeCover
public import LeanEval.Ore.Lie.ExcResidue.ThreeDataE8
public import LeanEval.Ore.Lie.ExcResidue.MatCover.SingerCover3_8

/-!
# E8(3): transport of the Singer-type cover from the companion matrix `S8F3` to the word `S₈`
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.LeanEval.Ore.ExcResidue.ThreeData

/-- A word in transvections conjugating the companion matrix to the word `S₈`. -/
@[expose] def gW8 : List (Fin 8 × Fin 8) :=
  [(2, 0), (3, 0), (5, 0), (6, 0), (6, 0), (1, 2), (2, 1), (5, 1), (5, 1), (6, 1), (6, 1), (2, 3), (2, 3), (1, 2), (3, 2), (7, 2), (7, 2), (3, 4), (2, 3), (4, 3), (6, 3), (7, 3), (7, 3), (4, 5), (0, 4), (1, 4), (3, 4), (5, 4), (7, 4), (5, 6), (1, 5), (1, 5), (2, 5), (2, 5), (3, 5), (3, 5), (4, 5), (4, 5), (6, 5), (6, 5), (7, 6), (7, 6), (6, 7), (6, 7), (0, 6), (0, 6), (1, 6), (2, 6), (2, 6), (3, 6), (5, 6), (5, 6), (7, 6), (7, 6), (0, 7), (0, 7), (1, 7), (1, 7), (2, 7)]

theorem g8_conj : twProd (ZMod 3) 7 gW8 * S8F3 = lw (ZMod 3) 7 lS8 * twProd (ZMod 3) 7 gW8 := by
  apply Subtype.ext
  decide +kernel

theorem cov_E8_F3 : ∀ A : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3),
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * lw (ZMod 3) 7 lS8 * P⁻¹ * (Q * lw (ZMod 3) 7 lS8 ^ ε * Q⁻¹) :=
  cover_transport S8F3 (lw (ZMod 3) 7 lS8) (twProd (ZMod 3) 7 gW8) g8_conj singer_cover8_F3

end CFSG.LeanEval.Ore.ExcResidue
