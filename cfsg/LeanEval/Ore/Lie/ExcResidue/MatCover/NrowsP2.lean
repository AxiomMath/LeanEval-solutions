module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.NrowsP
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Table4

/-!
# `bitMatP n (NrowsP L) = NstdL4 L n`
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Offset of the `j`-th block. -/
@[expose] def offL (L : List ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, dg4 (kPoly4 (L.getD i 0))

lemma offL_zero (L : List ℕ) : offL L 0 = 0 := by simp [offL]

lemma offL_cons_succ (k : ℕ) (L : List ℕ) (j : ℕ) :
    offL (k :: L) (j + 1) = dg4 (kPoly4 k) + offL L j := by
  simp only [offL]
  rw [Finset.sum_range_succ']
  simp [add_comm]

lemma blockEntry_spec : ∀ (L : List ℕ) (j j' a b : ℕ) (hj : j < L.length) (hj' : j' < L.length),
    a < dg4 (kPoly4 (L[j])) → b < dg4 (kPoly4 (L[j'])) →
    blockEntry L (offL L j + a) (offL L j' + b) =
      if j = j' then cmE4 (dg4 (kPoly4 (L[j]))) (fun i => cf (kPoly4 (L[j])).1 (kPoly4 (L[j])).2 i) a b
      else 0
  | [], j, j', a, b, hj, _, _, _ => by simp at hj
  | k :: L, j, j', a, b, hj, hj', ha, hb => by
    rcases j with _ | j <;> rcases j' with _ | j'
    · simp only [offL_zero, zero_add, blockEntry, List.getElem_cons_zero] at *
      simp [ha, hb]
    · simp only [offL_zero, zero_add, offL_cons_succ, blockEntry, List.getElem_cons_zero] at *
      have : ¬ (a < dg4 (kPoly4 k) ∧ dg4 (kPoly4 k) + offL L j' + b < dg4 (kPoly4 k)) := by omega
      have h2 : ¬ (dg4 (kPoly4 k) ≤ a) := by omega
      simp [this, h2]
    · simp only [offL_zero, zero_add, offL_cons_succ, blockEntry, List.getElem_cons_zero] at *
      have : ¬ (dg4 (kPoly4 k) + offL L j + a < dg4 (kPoly4 k) ∧ b < dg4 (kPoly4 k)) := by omega
      have h2 : ¬ (dg4 (kPoly4 k) ≤ b) := by omega
      simp [this, h2]
    · simp only [offL_cons_succ, blockEntry, List.getElem_cons_succ] at *
      have h1 : ¬ (dg4 (kPoly4 k) + offL L j + a < dg4 (kPoly4 k) ∧
          dg4 (kPoly4 k) + offL L j' + b < dg4 (kPoly4 k)) := by omega
      have h2 : dg4 (kPoly4 k) ≤ dg4 (kPoly4 k) + offL L j + a ∧
          dg4 (kPoly4 k) ≤ dg4 (kPoly4 k) + offL L j' + b := by omega
      rw [if_neg h1, if_pos h2]
      have e1 : dg4 (kPoly4 k) + offL L j + a - dg4 (kPoly4 k) = offL L j + a := by omega
      have e2 : dg4 (kPoly4 k) + offL L j' + b - dg4 (kPoly4 k) = offL L j' + b := by omega
      rw [e1, e2, blockEntry_spec L j j' a b (by simpa using hj) (by simpa using hj') ha hb]
      simp


lemma finSigma_val {r n : ℕ} (d : Fin r → ℕ) (h : ∑ j, d j = n) (j : Fin r) (a : Fin (d j)) :
    ((finSigmaFinEquiv.trans (finCongr h)) ⟨j, a⟩ : ℕ) = ∑ i ∈ Finset.range j, (if hi : i < r then d ⟨i, hi⟩ else 0) + a := by
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < r then d ⟨i, hi⟩ else 0) j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dif_pos (k.2.trans j.2)]
  rfl

lemma entry_helper {r n : ℕ} (d : Fin r → ℕ) (M : ∀ j, Matrix (Fin (d j)) (Fin (d j)) GF4)
    (h : ∑ j, d j = n) (j j' : Fin r) (a : Fin (d j)) (b : Fin (d j')) :
    ((Matrix.blockDiagonal' M).submatrix (finSigmaFinEquiv.trans (finCongr h)).symm
      (finSigmaFinEquiv.trans (finCongr h)).symm)
      ((finSigmaFinEquiv.trans (finCongr h)) ⟨j, a⟩) ((finSigmaFinEquiv.trans (finCongr h)) ⟨j', b⟩)
      = Matrix.blockDiagonal' M ⟨j, a⟩ ⟨j', b⟩ := by
  simp [Matrix.submatrix_apply]

lemma NstdL4_entry (L : List ℕ) (n : ℕ) (h : ∑ j : Fin L.length, wt4 (L.get j) = n)
    (x y : Fin n) : NstdL4 L n x y = blockEntry L x y := by
  unfold NstdL4
  rw [dif_pos h]
  obtain ⟨⟨j, a⟩, hx⟩ := (finSigmaFinEquiv.trans (finCongr h)).surjective x
  obtain ⟨⟨j', b⟩, hy⟩ := (finSigmaFinEquiv.trans (finCongr h)).surjective y
  have hxv : (x : ℕ) = offL L j + a := by
    rw [← hx, finSigma_val]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < L.length := lt_trans (Finset.mem_range.mp hi) j.2
    simp [this, offL, wt4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  have hyv : (y : ℕ) = offL L j' + b := by
    rw [← hy, finSigma_val]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < L.length := lt_trans (Finset.mem_range.mp hi) j'.2
    simp [this, offL, wt4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  have hE := entry_helper (fun j : Fin L.length => wt4 (L.get j))
    (fun j => cmBits4 (kPoly4 (L.get j))) h j j' a b
  have key : Nstd4 (fun j : Fin L.length => L.get j) n h x y =
      Matrix.blockDiagonal' (fun j => cmBits4 (kPoly4 (L.get j))) ⟨j, a⟩ ⟨j', b⟩ := by
    rw [← hx, ← hy]; exact hE
  rw [key, Matrix.blockDiagonal'_apply, hxv, hyv, blockEntry_spec L j j' a b j.2 j'.2 a.2 b.2]
  by_cases hjj : j = j'
  · subst hjj
    simp [cmBits4_eq_cmE4]
    rfl
  · have : (j : ℕ) ≠ j' := fun h' => hjj (Fin.ext h')
    simp [hjj, this]

theorem bitMatP_NrowsP (L : List ℕ) (n : ℕ) (h : ∑ j : Fin L.length, wt4 (L.get j) = n) :
    bitMatP n (NrowsP L) = NstdL4 L n := by
  ext x y
  simp only [bitMatP, Matrix.of_apply]
  rw [cf_NrowsP, NstdL4_entry L n h]

end CFSG.LeanEval.Ore.ExcResidue
