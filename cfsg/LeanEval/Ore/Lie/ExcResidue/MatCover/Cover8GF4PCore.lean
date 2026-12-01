module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8GF4P.Final
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cent4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrOK8

/-!
# Same-class cover of `SL_8(4)` by the source element `S8` (E8(4))

`S8 = [16384, 32769, 32772, 49168, 16448, 49408, 33792, 36864]` (base-4 rows, entry `j` of row `i`
is digit `j`) is the companion matrix of its characteristic polynomial (column convention).
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- The source element, as base-4 row numerals. -/
@[expose] def S8rows : List ℕ := [16384, 32769, 32772, 49168, 16448, 49408, 33792, 36864]

lemma S8P_eq : bitMatP 8 Cover8GF4P.S = bitMat4 8 S8rows := by decide +kernel

lemma S8_eq : bitMat4 8 S8rows = Matrix.of (fun (i j : Fin 8) =>
    (if (i : ℕ) = j + 1 then (1 : GF4) else 0) + (if (j : ℕ) + 1 = 8 then
      (fun k : ℕ => if k = 0 then (1 : GF4) else if k = 1 then GF4.w else if k = 2 then GF4.w
        else if k = 3 then GF4.v else if k = 4 then 1 else if k = 5 then GF4.v
        else if k = 6 then GF4.w else GF4.w) i else 0)) := by
  unfold S8rows
  decide +kernel

lemma S8_det : (bitMat4 8 S8rows).det = 1 := by
  rw [S8_eq]
  exact (det_comp_gen 8 (by norm_num) (fun k : ℕ => if k = 0 then (1 : GF4) else if k = 1 then GF4.w
    else if k = 2 then GF4.w else if k = 3 then GF4.v else if k = 4 then 1 else if k = 5 then GF4.v
    else if k = 6 then GF4.w else GF4.w)).trans (by simp)

/-- Centralizing elements of `S8` of determinant `ω`, `ω²` (rows of `G`, `G⁻¹`, `L`, `U`). -/
@[expose] def gW : List ℕ := [763, 2227, 8595, 34794, 7507, 29929, 53496, 16574]
@[expose] def giW : List ℕ := [16585, 33641, 36331, 63275, 40036, 45332, 17439, 36914]
@[expose] def lW : List ℕ := [1, 5, 21, 75, 341, 1710, 7140, 30391]
@[expose] def uW : List ℕ := [763, 2632, 10528, 35264, 46336, 22528, 24576, 49152]
@[expose] def gV : List ℕ := [45962, 8164, 44638, 56124, 57209, 8097, 44875, 27874]
@[expose] def giV : List ℕ := [46283, 2913, 62922, 48046, 23152, 1348, 52575, 60722]
@[expose] def lV : List ℕ := [1, 4, 21, 124, 383, 1287, 4342, 30505]
@[expose] def uV : List ℕ := [45962, 8164, 560, 57472, 26112, 1024, 61440, 32768]

set_option maxRecDepth 1000000 in
lemma S8_cent (d : GF4) (hd : d ≠ 0) : ∃ c Ci : Matrix (Fin 8) (Fin 8) GF4, c * Ci = 1 ∧ Ci * c = 1 ∧
    c * bitMat4 8 S8rows = bitMat4 8 S8rows * c ∧ c.det = d := by
  cases d with
  | z => exact absurd rfl hd
  | o => exact ⟨1, 1, by simp, by simp, by simp, by simp⟩
  | w =>
    exact cent_of_LU _ (bitMat4 8 gW) (bitMat4 8 giW) (bitMat4 8 lW) (bitMat4 8 uW) GF4.w
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | v =>
    exact cent_of_LU _ (bitMat4 8 gV) (bitMat4 8 giV) (bitMat4 8 lV) (bitMat4 8 uV) GF4.v
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The cover of `SL_8(4)` by the class of `S8`, `ε = +1`. -/
theorem e8_cover_core (A : Matrix.SpecialLinearGroup (Fin 8) GF4) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 8) GF4,
      A = P * ⟨bitMat4 8 S8rows, S8_det⟩ * P⁻¹ * (Q * ⟨bitMat4 8 S8rows, S8_det⟩ * Q⁻¹) :=
  cover_generic4M (by norm_num) irrOK8 (bitMat4 8 S8rows) S8_det S8_cent
    (by rw [← S8P_eq]; exact Cover8GF4P.sound) A

end CFSG.LeanEval.Ore.ExcResidue
