module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits16
public import LeanEval.Ore.Lie.ExcResidue.MatCover.DetBlock

/-!
# Determinant of `Nstd16`
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue

lemma neg_gf16 : ∀ x : GF16, -x = x := fun _ => rfl

lemma det_comp_gen16 (d : ℕ) (hd : 0 < d) (c : ℕ → GF16) :
    (Matrix.of fun (i j : Fin d) =>
      (if (i : ℕ) = j + 1 then (1 : GF16) else 0) + (if (j : ℕ) + 1 = d then c i else 0)).det
      = c 0 := by
  cases d with
  | zero => omega
  | succ k =>
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last k)]
    · have hsub : (Matrix.of fun (i j : Fin (k + 1)) =>
          (if (i : ℕ) = j + 1 then (1 : GF16) else 0) + (if (j : ℕ) + 1 = k + 1 then c i else 0)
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
      rw [hsub, Matrix.det_one, neg_gf16 (1 : GF16), one_pow, one_mul, mul_one]
      simp
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext (by simp [h]))
      simp [hjk]
    · simp

lemma det_cmB16 (k : ℕ) (hp : 0 < wt16 k) : (cmB16 k).det = (kcoef k).getD 0 0 := by
  have h := det_comp_gen16 (wt16 k) hp (fun i => (kcoef k).getD i 0)
  unfold cmB16
  simp only [cmEntry, neg_gf16]
  exact h

/-- Determinant of `Nstd16` as a product over the keys. -/
lemma det_Nstd16 {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt16 (key j) = n)
    (hpos : ∀ j, 0 < wt16 (key j)) :
    (Nstd16 key n h).det = ∏ j, (kcoef (key j)).getD 0 0 := by
  unfold Nstd16
  refine (Matrix.det_submatrix_equiv_self
    ((finSigmaFinEquiv.trans (finCongr h)).symm : Fin n ≃ (Σ j : Fin r, Fin (wt16 (key j))))
    (Matrix.blockDiagonal' fun j => cmB16 (key j))).trans ?_
  exact (det_blockDiagonal'' r (fun j => wt16 (key j))
    (fun j => cmB16 (key j))).trans
    (Finset.prod_congr rfl fun j _ => det_cmB16 _ (hpos j))

/-- The determinant of a key list, computed on the keys. -/
@[expose] def detKey16 (L : List ℕ) : GF16 := (L.map detc16).prod

end CFSG.LeanEval.Ore.ExcResidue
