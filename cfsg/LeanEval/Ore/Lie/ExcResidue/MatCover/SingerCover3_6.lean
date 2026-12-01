module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.Main
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Outer cover of `SL_6(3)` by `g` and `g⁻¹`

`gM6 = diag(1) ⊕ companion(X⁵ - X + 1)` has determinant `-1` and is not in `SL_6(3)`.
Every `A ∈ SL_6(3)` with `A ≠ -1` is `P g P⁻¹ · Q g⁻¹ Q⁻¹` with `P, Q ∈ SL_6(3)`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- The outer source element. -/
@[expose] def gM6 : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0]

lemma gM6_eq : F3.m3Mat 6 F3.Cover3neg_6.S = gM6 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

lemma gM6_inv : F3.m3Mat 6 F3.Cover3neg_6.Si = gM6⁻¹ := by
  rw [← gM6_eq]
  exact (Matrix.inv_eq_right_inv F3.Cover3neg_6.S_mul).symm

theorem cov_outer_F3_6 (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3))
    (hA : (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) ≠ -1) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3),
      (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) =
        (P : Matrix (Fin 6) (Fin 6) (ZMod 3)) * gM6 * ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
          Matrix (Fin 6) (Fin 6) (ZMod 3)) *
        ((Q : Matrix (Fin 6) (Fin 6) (ZMod 3)) * gM6⁻¹ *
          ((Q⁻¹ : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) : Matrix (Fin 6) (Fin 6) (ZMod 3))) := by
  obtain ⟨P, Pi, Q, Qi, h1, h2, h3, h4, hd1, hd2, hA'⟩ := F3.Cover3neg_6.cover_neg A hA
  refine ⟨F3.slOfInv3 P Pi h1 h2 hd1, F3.slOfInv3 Q Qi h3 h4 hd2, ?_⟩
  rw [F3.slOfInv3_inv _ _ h1 h2 hd1 (F3.det_inv_of_mul _ _ h1 hd1),
    F3.slOfInv3_inv _ _ h3 h4 hd2 (F3.det_inv_of_mul _ _ h3 hd2)]
  simp only [F3.slOfInv3_coe]
  rw [hA', gM6_inv, ← gM6_eq]

end CFSG.LeanEval.Ore.ExcResidue
