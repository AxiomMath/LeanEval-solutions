module

public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp

/-!
# Fi24-D: Boolean certificates for commutator witnesses and element orders (kernel-evaluated)

* `commChk wr wx wy = true` ⇒ `wordElt wr ∈ commutatorSet J`.
* `ordChk w o mv = true` ⇒ `orderOf (wordElt w) = o`; `mv` lists, for every prime `p ∣ o`, a chain base
  point (index `t < 6`) moved by `(wordElt w)^(o/p)`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.Perm.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Boolean certificate for a commutator witness: the word `wr` agrees on the chain base points with the commutator of the words `wx` and `wy`. -/
@[expose] noncomputable def commChk (wr wx wy : List ℕ) : Bool :=
  (wr ++ wx ++ wy).all (fun l => decide (l < 26)) &&
  (List.range 6).all (fun t =>
    evS (wx ++ wy ++ invW wx ++ invW wy).reverse cb[t]! == evS wr.reverse cb[t]!)

/-- If `commChk wr wx wy` holds then `wordElt wr` is a commutator in `J`. -/
theorem commChk_sound {wr wx wy : List ℕ} (h : commChk wr wx wy = true) :
    wordElt wr ∈ commutatorSet J := by
  unfold commChk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hlt : ∀ l ∈ wr ++ wx ++ wy, l < 26 := fun l hl => by simpa using h1 l hl
  refine mem_comm_of_ev wr wx wy (fun l hl => hlt l ?_) (fun l hl => hlt l ?_) (fun l hl => hlt l ?_) ?_
  · simp [hl]
  · simp [hl]
  · simp [hl]
  · intro t ht
    simpa using h2 t (List.mem_range.2 ht)

/-- `k`-fold application of the word `w` to a point, forcing each intermediate point -/
@[expose] noncomputable def appN (w : List ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if evS w.reverse x < 306936 then appN w k (evS w.reverse x) else 0

/-- The index action of the `k`-th power of `wordElt w` is the `k`-fold iterate `appN w k` of the word evaluation. -/
theorem idx_pow_wordElt (w : List ℕ) (hw : ∀ l ∈ w, l < 26) (k : ℕ) :
    ∀ x < 306936, idx 306936 (wordElt w ^ k) x = appN w k x := by
  induction k with
  | zero => intro x hx; rw [pow_zero, idx_one]; rfl
  | succ k ih =>
    intro x hx
    have hr : ∀ l ∈ w.reverse, l < 26 := fun l hl => hw l (List.mem_reverse.1 hl)
    have hv : evS w.reverse x < 306936 := (evS_append w.reverse [] hr x hx).2
    have e : appN w (k + 1) x = appN w k (evS w.reverse x) := by
      show (if evS w.reverse x < 306936 then appN w k (evS w.reverse x) else 0) = _
      rw [if_pos hv]
    rw [e, pow_succ, idx_mul, ← ih _ hv, idx_wordElt_ev w hw x hx, evS_reverse w hw x hx]

/-- Boolean certificate that the word `w` has order `o`: `w^o` fixes the chain base points and, for each prime `p ∣ o`, the point listed in `mv` is moved by `w^(o/p)`. -/
@[expose] noncomputable def ordChk (w : List ℕ) (o : ℕ) (mv : List (ℕ × ℕ)) : Bool :=
  w.all (fun l => decide (l < 26)) && decide (0 < o) &&
  (List.range 6).all (fun t => appN w o cb[t]! == cb[t]!) &&
  (List.range (o + 1)).all (fun p =>
    !(decide (Nat.Prime p) && decide (p ∣ o)) ||
    mv.any (fun q => q.1 == p && decide (q.2 < 6) && (appN w (o / p) cb[q.2]! != cb[q.2]!)))

/-- If `ordChk w o mv` holds then `wordElt w` has order exactly `o`. -/
theorem ordChk_sound {w : List ℕ} {o : ℕ} {mv : List (ℕ × ℕ)} (h : ordChk w o mv = true) :
    orderOf (wordElt w) = o := by
  unfold ordChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, ho⟩, h1⟩, h2⟩ := h
  have hw' : ∀ l ∈ w, l < 26 := hw
  have hlt : ∀ t < 6, cb[t]! < 306936 := by decide
  have key : ∀ k, ∀ t < 6, idx 306936 (wordElt w ^ k) chainBase[t]! = appN w k cb[t]! := by
    intro k t ht
    rw [chainBase_eq t ht, idx_pow_wordElt w hw' k _ (hlt t ht)]
  apply orderOf_eq_of_pow_and_pow_div_prime ho
  · apply eq_of_base
    intro t ht
    rw [key o t ht, idx_one]
    have := h1 t (List.mem_range.2 ht)
    rw [chainBase_eq t ht]
    simpa using this
  · intro p hp hpo h1'
    have hpo' : p ∈ List.range (o + 1) := List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd ho hpo))
    have h3 := h2 p hpo'
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h3
    rcases h3 with h3 | ⟨q, hq, ⟨hq1, hq2⟩, hq3⟩
    · rcases h3 with h3 | h3
      · exact h3 hp
      · exact h3 hpo
    · rw [hq1] at *
      apply hq3
      have e := key (o / p) q.2 hq2
      rw [h1', idx_one, chainBase_eq q.2 hq2] at e
      exact e.symm

end CFSG.LeanEval.Ore.Fi24D
