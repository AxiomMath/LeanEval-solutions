module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3neg_6.Final

public section

namespace CFSG.LeanEval.Ore.ExcResidue.F3.Cover3neg_6

open CFSG.LeanEval.Ore.ExcResidue.F3

set_option maxRecDepth 100000 in
lemma S_mul : m3Mat 6 S * m3Mat 6 Si = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S_mul' : m3Mat 6 Si * m3Mat 6 S = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hsp : (special.map dK).prod ≠ 1 ∨ NstdL3 special 6 = -1 := by
  first | exact Or.inl (by decide +kernel) | exact Or.inr (by decide +kernel)

/-- For `A ∈ SL_6(3)`, `A ≠ -1`: `A = P S P⁻¹ · Q S⁻¹ Q⁻¹` with `P, Q ∈ SL`. -/
theorem cover_neg (A : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3))
    (hA : (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) ≠ -1) :
    ∃ P Pi Q Qi : Matrix (Fin 6) (Fin 6) (ZMod 3), P * Pi = 1 ∧ Pi * P = 1 ∧ Q * Qi = 1 ∧
      Qi * Q = 1 ∧ P.det = 1 ∧ Q.det = 1 ∧
      (A : Matrix (Fin 6) (Fin 6) (ZMod 3)) =
        P * m3Mat 6 S * Pi * (Q * m3Mat 6 Si * Qi) := by
  obtain ⟨Zm, Zmi, h1, h2, h3, h4⟩ := zChk_sound z_ok
  exact cover_matrix3_neg (by norm_num) S Si Bk special S_mul S_mul' bk_ok sound hsp
    Zm Zmi h1 h2 h3 h4 A hA

end CFSG.LeanEval.Ore.ExcResidue.F3.Cover3neg_6
