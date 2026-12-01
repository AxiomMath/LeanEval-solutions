module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Reduce2
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Reduce3

@[expose] public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open Matrix

theorem rep3_cyc (t s : F3) : rep3 (3 * t.val + s.val) = !![0, 0, 1; 1, 0, -s; 0, 1, t] := by
  have h1 := ZMod.val_lt t
  have h2 := ZMod.val_lt s
  have e1 : (3 * t.val + s.val) % 3 = s.val := by omega
  have e2 : (3 * t.val + s.val) / 3 = t.val := by omega
  have e3 : 3 * t.val + s.val < 9 := by omega
  simp [rep3, e1, e2, e3]

def colsT (u v w : T3) : Matrix (Fin 3) (Fin 3) F3 :=
  !![u.1, v.1, w.1; u.2.1, v.2.1, w.2.1; u.2.2, v.2.2, w.2.2]

theorem det_colsT (u v w : T3) : (colsT u v w).det = D3 u v w := by
  simp [colsT, D3, Matrix.det_fin_three]; ring

theorem mul_colsT (a b c d e f g h i : F3) (u v w : T3) :
    !![a, b, c; d, e, f; g, h, i] * colsT u v w =
      colsT ((M3.mk a b c d e f g h i).ap u) ((M3.mk a b c d e f g h i).ap v)
        ((M3.mk a b c d e f g h i).ap w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colsT, M3.ap, Matrix.mul_apply, Fin.sum_univ_three]

theorem colsT_mul_comp (u v w : T3) (t s : F3) :
    colsT u v w * !![0, 0, 1; 1, 0, -s; 0, 1, t] = colsT v w (u - s • v + t • w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colsT, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem colsT_mul_dg (u v w : T3) : colsT u v w * rep3 10 = colsT (-u) (-v) w := by
  have h2 : (2 : F3) = -1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colsT, rep3, Matrix.mul_apply, Fin.sum_univ_three, h2]

theorem colsT_mul_jordan (u v w : T3) : colsT u v w * rep3 11 = colsT u (u + v) w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colsT, rep3, Matrix.mul_apply, Fin.sum_univ_three]

theorem red3 (A : Matrix (Fin 3) (Fin 3) F3) (h : A.det = 1) :
    ∃ i : ℕ, i < 12 ∧ ∃ R : Matrix (Fin 3) (Fin 3) F3, R.det ≠ 0 ∧ A * R = R * rep3 i := by
  obtain ⟨a, b, c, d, e, f, g, hh, i, rfl⟩ : ∃ a b c d e f g h i : F3,
      A = !![a, b, c; d, e, f; g, h, i] := ⟨_, _, _, _, _, _, _, _, _, Matrix.eta_fin_three A⟩
  have hd : (M3.mk a b c d e f g hh i).det = 1 := by
    unfold M3.det
    rw [Matrix.det_fin_three] at h
    simp at h
    simp only []
    linear_combination h
  rcases key3 a b c d e f g hh i hd with ⟨v, h1, h2⟩ | h1 | ⟨r1, e1, r2, e2, r3, e3, hdd⟩ |
      ⟨r1, e1, r2, e2, r3, e3, hdd⟩
  · have hi : 3 * (M3.mk a b c d e f g hh i).tr.val + (M3.mk a b c d e f g hh i).minors.val < 12 := by
      have := ZMod.val_lt (M3.mk a b c d e f g hh i).tr
      have := ZMod.val_lt (M3.mk a b c d e f g hh i).minors
      omega
    refine ⟨_, hi, colsT v ((M3.mk a b c d e f g hh i).ap v) ((M3.mk a b c d e f g hh i).ap
      ((M3.mk a b c d e f g hh i).ap v)), by rw [det_colsT]; exact h1, ?_⟩
    rw [rep3_cyc, mul_colsT, colsT_mul_comp, h2]
  · obtain ⟨ha, hb, hc, hd', he, hf, hg, hh', hi⟩ := h1
    subst ha hb hc hd' he hf hg hh' hi
    refine ⟨9, by norm_num, 1, by simp, ?_⟩
    have : (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) F3) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [this, rep3]
  · refine ⟨10, by norm_num, colsT r1 r2 r3, by rw [det_colsT]; exact hdd, ?_⟩
    rw [mul_colsT, colsT_mul_dg, e1, e2, e3]
  · refine ⟨11, by norm_num, colsT r1 r2 r3, by rw [det_colsT]; exact hdd, ?_⟩
    rw [mul_colsT, colsT_mul_jordan, e1, e2, e3]

end CFSG.LeanEval.Ore.ExcResidue.F4Three
