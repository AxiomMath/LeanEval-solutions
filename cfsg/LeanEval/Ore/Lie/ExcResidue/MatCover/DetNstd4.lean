module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.DetBlock

/-!
# Determinant of `Nstd4`
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

lemma neg_one_gf4 : (-1 : GF4) = 1 := by decide

lemma det_comp_gen (d : ℕ) (hd : 0 < d) (c : ℕ → GF4) :
    (Matrix.of fun (i j : Fin d) =>
      (if (i : ℕ) = j + 1 then (1 : GF4) else 0) + (if (j : ℕ) + 1 = d then c i else 0)).det
      = c 0 := by
  cases d with
  | zero => omega
  | succ k =>
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last k)]
    · have hsub : (Matrix.of fun (i j : Fin (k + 1)) =>
          (if (i : ℕ) = j + 1 then (1 : GF4) else 0) + (if (j : ℕ) + 1 = k + 1 then c i else 0)
          ).submatrix Fin.succ (Fin.last k).succAbove = 1 := by
        ext i b
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_succ,
          Fin.coe_castSucc, Matrix.one_apply]
        have hb := b.isLt
        have hbk : (b : ℕ) ≠ k := by omega
        by_cases h : i = b
        · subst h; simp [hbk]
        · have : ¬ (i : ℕ) + 1 = b + 1 := fun h' => h (Fin.ext (by omega))
          have h2 : (i : ℕ) ≠ b := fun h' => h (Fin.ext h')
          simp [h, h2, hbk]
      rw [hsub, Matrix.det_one, neg_one_gf4, one_pow, one_mul, mul_one]
      simp
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext (by simp [h]))
      simp [hjk]
    · simp

lemma det_cmBits4 (p : ℕ × ℕ) (hp : 0 < dg4 p) : (cmBits4 p).det = cf p.1 p.2 0 :=
  det_comp_gen (dg4 p) hp (fun i => cf p.1 p.2 i)

/-- Determinant of `Nstd4` as a product over the keys. -/
lemma det_Nstd4 {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt4 (key j) = n)
    (hpos : ∀ j, 0 < wt4 (key j)) :
    (Nstd4 key n h).det = ∏ j, cf (kPoly4 (key j)).1 (kPoly4 (key j)).2 0 := by
  unfold Nstd4
  refine (Matrix.det_submatrix_equiv_self
    ((finSigmaFinEquiv.trans (finCongr h)).symm : Fin n ≃ (Σ j : Fin r, Fin (wt4 (key j))))
    (Matrix.blockDiagonal' fun j => cmBits4 (kPoly4 (key j)))).trans ?_
  exact (det_blockDiagonal'' r (fun j => dg4 (kPoly4 (key j)))
    (fun j => cmBits4 (kPoly4 (key j)))).trans
    (Finset.prod_congr rfl fun j _ => det_cmBits4 _ (hpos j))

/-- The determinant of a key list, computed on the keys. -/
@[expose] def detKey (L : List ℕ) : GF4 := (L.map detc).prod

end CFSG.LeanEval.Ore.ExcResidue
