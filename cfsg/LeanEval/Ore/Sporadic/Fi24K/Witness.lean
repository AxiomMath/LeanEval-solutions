module

public import LeanEval.Ore.Sporadic.Fi24K.Fusion

/-!
# Fi24': conjugation witnesses by evaluation on chain base points

For Fi24 words `wk, wg, wx` (letters `±(j+1)` ↔ `gs j`, as in `extWord`), the relation
`IsConj (extWord wk) (extWord wg)` follows from `x k = g x` checked on the six base points
`chainBase`, each evaluated through any letter table `T` representing the letters
(`evalW T w p = w.foldr T p`).  `letterT` instantiates `T` with the corpus tables `letters`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24K

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

/-- Evaluation of a word at a point: the rightmost letter acts first. -/
@[expose] def evalW (T : ℤ → ℕ → ℕ) (w : List ℤ) (p : ℕ) : ℕ := w.foldr T p

theorem idx_extWord (T : ℤ → ℕ → ℕ) (w : List ℤ)
    (hT : ∀ z ∈ w, ∀ q < 306936, idx 306936 (genLetterG z) q = T z q) :
    ∀ p < 306936, idx 306936 (extWord w) p = evalW T w p := by
  induction w with
  | nil => intro p _; simp [extWord, wordG, evalW, idx_one]
  | cons z w ih =>
    intro p hp
    have ih' := ih (fun z' hz' => hT z' (List.mem_cons_of_mem _ hz')) p hp
    have e : extWord (z :: w) = genLetterG z * extWord w := by
      simp [extWord, wordG]
    have hlt : evalW T w p < 306936 := ih' ▸ idx_lt _ hp
    rw [e, idx_mul, ih', hT z List.mem_cons_self _ hlt]
    rfl

/-- Letter table `z ↦ letters[2(|z|-1) (+1 if z<0)]`. -/
@[expose] noncomputable def letterT (z : ℤ) (p : ℕ) : ℕ :=
  ap Sporadic.Fi24.letters[(if 0 < z then 2 * (z.natAbs - 1) else 2 * (z.natAbs - 1) + 1)]! p

theorem idx_genLetterG {z : ℤ} (h1 : 1 ≤ z.natAbs) (h2 : z.natAbs ≤ 13) {q : ℕ} (hq : q < 306936) :
    idx 306936 (genLetterG z) q = letterT z q := by
  have hw : chainWords.size = 13 := by
    exact actionFacts.words_size
  have hl : (if 0 < z then 2 * (z.natAbs - 1) else 2 * (z.natAbs - 1) + 1) <
      Sporadic.Fi24.letters.size := by
    rw [letters_size, hw]; split_ifs <;> omega
  have h := rep_pairG_all _ hl q hq
  unfold letterT
  rw [h]
  by_cases hz : 0 < z
  · have e1 : pairG gs (2 * (z.natAbs - 1)) = genLetterG z := by
      have : (2 * (z.natAbs - 1)) % 2 = 0 := by omega
      have e2 : (2 * (z.natAbs - 1)) / 2 = z.natAbs - 1 := by omega
      simp only [pairG, this, e2, if_true, genLetterG, hz]
    simp only [hz, if_true, e1]
  · have e1 : pairG gs (2 * (z.natAbs - 1) + 1) = genLetterG z := by
      have : (2 * (z.natAbs - 1) + 1) % 2 = 1 := by omega
      have e2 : (2 * (z.natAbs - 1) + 1) / 2 = z.natAbs - 1 := by omega
      simp only [pairG, this, e2, genLetterG, hz]
      simp
    simp only [hz, if_false, e1]

/-- **Witness criterion.**  `x k = g x` checked on the six base points through the table `T`. -/
theorem isConj_of_eval (T : ℤ → ℕ → ℕ) (wk wg wx : List ℤ)
    (hT : ∀ z ∈ wx ++ wk ++ wg, ∀ q < 306936, idx 306936 (genLetterG z) q = T z q)
    (h : ∀ t < chainBase.size,
      evalW T (wx ++ wk) chainBase[t]! = evalW T (wg ++ wx) chainBase[t]!) :
    IsConj (extWord wk) (extWord wg) := by
  refine isConj_of_base (extWord wx) (extWord wk) (extWord wg) fun t ht => ?_
  have hb := chainBase_get_lt ht
  rw [← extWord_append, ← extWord_append,
    idx_extWord T (wx ++ wk) (fun z hz => hT z (by simp only [List.mem_append] at hz ⊢; tauto)) _ hb,
    idx_extWord T (wg ++ wx) (fun z hz => hT z (by simp only [List.mem_append] at hz ⊢; tauto)) _ hb]
  exact h t ht

/-- Same with the corpus letter tables; all letters must be in `±1 … ±13`. -/
theorem isConj_of_letterEval (wk wg wx : List ℤ)
    (hw : ∀ z ∈ wx ++ wk ++ wg, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13)
    (h : ∀ t < chainBase.size,
      evalW letterT (wx ++ wk) chainBase[t]! = evalW letterT (wg ++ wx) chainBase[t]!) :
    IsConj (extWord wk) (extWord wg) :=
  isConj_of_eval letterT wk wg wx (fun z hz q hq => idx_genLetterG (hw z hz).1 (hw z hz).2 hq) h

/-- **Template for the fusion witnesses.**  The Fi23 word `w` (letters `0 ↦ a`, `1 ↦ b`), seen in
`M ≤ J` through `fi23EquivM.symm`, is `J`-conjugate to `extWord wg` once `x k = g x` holds on the
base points for the Fi24 word `x = wx`. -/
theorem isConj_fi23word (w : List ℕ) (wg wx : List ℤ)
    (hw : ∀ z ∈ wx ++ liftWord w ++ wg, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13)
    (h : ∀ t < chainBase.size,
      evalW letterT (wx ++ liftWord w) chainBase[t]! = evalW letterT (wg ++ wx) chainBase[t]!) :
    IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ w) : M) : J) (extWord wg) := by
  have e : fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ w) = liftM w := by
    rw [← fi23EquivM_liftM, MulEquiv.symm_apply_apply]
  rw [e, liftM_val]
  exact isConj_of_letterEval _ _ _ hw h

end CFSG.LeanEval.Ore.Fi24K
