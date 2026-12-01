module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.DetS3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3_8.Final

public section

namespace CFSG.LeanEval.Ore.ExcResidue.F3.Cover3_8

open CFSG.LeanEval.Ore.ExcResidue.F3 CFSG.LeanEval.Ore.ExcResidue.PolyL

set_option maxRecDepth 100000 in
lemma S_mul : m3Mat 8 S * m3Mat 8 Si = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S_mul' : m3Mat 8 Si * m3Mat 8 S = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma S_entry : ∀ i j : Fin 8, m3Mat 8 S i j = cmEntry 8 (fun t => fl.getD t 0) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
lemma S_det : (m3Mat 8 S).det = 1 := by
  rw [det_m3Mat_comp 8 S fl (by decide +kernel) (by decide +kernel) S_entry]
  decide +kernel

/-- The Singer element: companion matrix of the polynomial `fl`. -/
@[expose] def Sg : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3) := slOfInv3 _ _ S_mul S_mul' S_det

set_option maxRecDepth 100000 in
theorem hsp : (special.map dK).prod ≠ 1 := by decide +kernel

theorem singer_cover (A : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * Sg * P⁻¹ * (Q * Sg ^ ε * Q⁻¹) := by
  obtain ⟨Zm, Zmi, h1, h2, h3, h4⟩ := zChk_sound z_ok
  exact cover_generic3 (by norm_num) S Si Bk special S_mul S_mul' S_det bk_ok sound hsp
    Zm Zmi h1 h2 h3 h4 A

end CFSG.LeanEval.Ore.ExcResidue.F3.Cover3_8
