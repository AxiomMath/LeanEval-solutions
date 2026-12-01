module

public import LeanEval.Ore.Sporadic.ONan.K.Dat

/-!
# O'Nan, class certificate of `L3(7):2`: the block layer (Boolean checks)

`BE` packs the block number (9 bits) of each of the `n` points; `C, Ci` are the packed (9 bit)
permutations of the blocks induced by `a'`, `b'` and their inverses.
-/

public section

namespace CFSG.LeanEval.Ore.ONK

/-- block numbers are `< N` -/
@[expose] noncomputable def bOK (n BE N : ℕ) : Bool :=
  (List.range n).all fun i => decide (rd 9 BE i < N)

/-- every block is hit -/
@[expose] noncomputable def sOK (n BE N : ℕ) : Bool :=
  (List.range N).all fun j => (List.range n).any fun i => decide (rd 9 BE i = j)

/-- `β ∘ T = C ∘ β` -/
@[expose] noncomputable def eOK (n BE T C : ℕ) : Bool :=
  (List.range n).all fun i => decide (rd 9 BE (rd 13 T i) = rd 9 C (rd 9 BE i))

/-- `C, Ci` are mutually inverse permutations of `Fin N` -/
@[expose] noncomputable def pOK (N C Ci : ℕ) : Bool :=
  (List.range N).all fun j => decide (rd 9 C j < N) && decide (rd 9 Ci j < N) &&
    decide (rd 9 C (rd 9 Ci j) = j) && decide (rd 9 Ci (rd 9 C j) = j)

theorem pOK_spec {N C Ci : ℕ} (h : pOK N C Ci = true) {j : ℕ} (hj : j < N) :
    rd 9 C j < N ∧ rd 9 Ci j < N ∧ rd 9 C (rd 9 Ci j) = j ∧ rd 9 Ci (rd 9 C j) = j := by
  unfold pOK at h
  have := (List.all_eq_true.1 h) j (List.mem_range.2 hj)
  simpa [and_assoc] using this

/-- the permutation of `Fin N` with packed table `C` and inverse table `Ci` -/
@[expose] noncomputable def mkPerm {N C Ci : ℕ} (h : pOK N C Ci = true) : Equiv.Perm (Fin N) where
  toFun j := ⟨rd 9 C j.val, (pOK_spec h j.isLt).1⟩
  invFun j := ⟨rd 9 Ci j.val, (pOK_spec h j.isLt).2.1⟩
  left_inv j := Fin.ext (by
    show rd 9 Ci (rd 9 C j.val) = j.val
    exact (pOK_spec h j.isLt).2.2.2)
  right_inv j := Fin.ext (by
    show rd 9 C (rd 9 Ci j.val) = j.val
    exact (pOK_spec h j.isLt).2.2.1)

theorem mkPerm_apply {N C Ci : ℕ} (h : pOK N C Ci = true) (j : Fin N) :
    (mkPerm h j).val = rd 9 C j.val := rfl

theorem mkPerm_inv_apply {N C Ci : ℕ} (h : pOK N C Ci = true) (j : Fin N) :
    ((mkPerm h)⁻¹ j).val = rd 9 Ci j.val := rfl

theorem bOK_spec {n BE N : ℕ} (h : bOK n BE N = true) {i : ℕ} (hi : i < n) : rd 9 BE i < N := by
  unfold bOK at h
  simpa using (List.all_eq_true.1 h) i (List.mem_range.2 hi)

/-- the block map -/
@[expose] noncomputable def beta {n BE N : ℕ} (h : bOK n BE N = true) (i : Fin n) : Fin N :=
  ⟨rd 9 BE i.val, bOK_spec h i.isLt⟩

theorem beta_surj {n BE N : ℕ} (hb : bOK n BE N = true) (hs : sOK n BE N = true) :
    Function.Surjective (beta hb) := by
  intro j
  unfold sOK at hs
  have := (List.all_eq_true.1 hs) j.val (List.mem_range.2 j.isLt)
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at this
  obtain ⟨i, hi, he⟩ := this
  exact ⟨⟨i, hi⟩, Fin.ext he⟩

theorem beta_equiv {n BE N T C Ci : ℕ} (hb : bOK n BE N = true) (he : eOK n BE T C = true)
    (hp : pOK N C Ci = true) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, (σ i).val = rd 13 T i.val)
    (i : Fin n) : beta hb (σ i) = mkPerm hp (beta hb i) := by
  apply Fin.ext
  unfold eOK at he
  have := (List.all_eq_true.1 he) i.val (List.mem_range.2 i.isLt)
  simp only [decide_eq_true_eq] at this
  show rd 9 BE (σ i).val = rd 9 C (rd 9 BE i.val)
  rw [hσ]; exact this

theorem beta_equiv' {n BE N T C : ℕ} (hb : bOK n BE N = true) (he : eOK n BE T C = true)
    (A' : Equiv.Perm (Fin N)) (hA' : ∀ j : Fin N, (A' j).val = rd 9 C j.val)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, (σ i).val = rd 13 T i.val)
    (i : Fin n) : beta hb (σ i) = A' (beta hb i) := by
  apply Fin.ext
  unfold eOK at he
  have := (List.all_eq_true.1 he) i.val (List.mem_range.2 i.isLt)
  simp only [decide_eq_true_eq] at this
  show rd 9 BE (σ i).val = (A' (beta hb i)).val
  rw [hA', hσ]; exact this

end CFSG.LeanEval.Ore.ONK
