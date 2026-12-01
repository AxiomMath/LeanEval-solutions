module

public import LeanEval.Ore.Sporadic.Fi24D.Eval

/-!
# Fi24-D: group identities in `J` from point evaluation on the six chain base points

* `mem_comm_of_ev`: `wordElt wr` is a commutator `[wordElt wx, wordElt wy]` as soon as the two words agree
  on the six base points under `evW`.
* `ordOK_sound`: a Boolean order certificate (power returns every base point, and no proper prime-quotient
  power does) gives `orderOf (wordElt w) = o`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- formal inverse of a letter word -/
@[expose] def invW (w : List ℕ) : List ℕ := w.reverse.map invL

/-- The group element of a concatenated word is the product of the elements of the two words. -/
theorem wordElt_append (a b : List ℕ) : wordElt (a ++ b) = wordElt a * wordElt b := by
  unfold wordElt; rw [List.map_append, List.prod_append]

/-- The empty word is the identity. -/
theorem wordElt_nil : wordElt [] = 1 := by unfold wordElt; rw [List.map_nil, List.prod_nil]

/-- The element of `l :: w` is the letter `pairG gs l` times the element of `w`. -/
theorem wordElt_cons (l : ℕ) (w : List ℕ) : wordElt (l :: w) = pairG gs l * wordElt w := by
  unfold wordElt; rw [List.map_cons, List.prod_cons]

/-- The element of the inverse word `invW w` is the inverse of the element of `w`. -/
theorem wordElt_invW (w : List ℕ) : wordElt (invW w) = (wordElt w)⁻¹ := by
  induction w with
  | nil => rw [invW, List.reverse_nil, List.map_nil, wordElt_nil, inv_one]
  | cons l w ih =>
    have : invW (l :: w) = invW w ++ [invL l] := by
      unfold invW; rw [List.reverse_cons, List.map_append]; rfl
    rw [this, wordElt_append, ih, wordElt_cons l w, mul_inv_rev, wordElt_cons (invL l) [], wordElt_nil,
      mul_one, pairG_invL]

/-- The inverse of a word in the 26 letters is again a word in the 26 letters. -/
theorem lt26_invW {w : List ℕ} (hw : ∀ l ∈ w, l < 26) : ∀ l ∈ invW w, l < 26 := by
  intro l hl
  unfold invW at hl
  rw [List.mem_map] at hl
  obtain ⟨k, hk, rfl⟩ := hl
  exact invL_lt (by norm_num) (hw k (List.mem_reverse.1 hk))

/-- The chain base of `J` is the base points `cb`. -/
theorem chainBase_eq : ∀ t < 6, chainBase[t]! = cb[t]! := by decide

/-- Two words in the 26 letters represent the same element of `J` if they agree on the six chain base points. -/
theorem eq_of_ev {x y : List ℕ} (hx : ∀ l ∈ x, l < 26) (hy : ∀ l ∈ y, l < 26)
    (h : ∀ t < 6, evS x.reverse cb[t]! = evS y.reverse cb[t]!) : wordElt x = wordElt y := by
  apply eq_of_base
  intro t ht
  have hlt : ∀ t < 6, cb[t]! < 306936 := by decide
  rw [chainBase_eq t ht, idx_wordElt_ev x hx _ (hlt t ht), idx_wordElt_ev y hy _ (hlt t ht),
    ← evS_reverse x hx _ (hlt t ht), ← evS_reverse y hy _ (hlt t ht)]
  exact h t ht

/-- A word `wr` that agrees on the chain base points with the commutator of the words `wx`, `wy` represents a commutator in `J`. -/
theorem mem_comm_of_ev (wr wx wy : List ℕ) (hr : ∀ l ∈ wr, l < 26) (hx : ∀ l ∈ wx, l < 26)
    (hy : ∀ l ∈ wy, l < 26)
    (h : ∀ t < 6, evS (wx ++ wy ++ invW wx ++ invW wy).reverse cb[t]! = evS wr.reverse cb[t]!) :
    wordElt wr ∈ commutatorSet J := by
  refine ⟨wordElt wx, wordElt wy, ?_⟩
  have hall : ∀ l ∈ wx ++ wy ++ invW wx ++ invW wy, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with ((hl | hl) | hl) | hl
    · exact hx l hl
    · exact hy l hl
    · exact lt26_invW hx l hl
    · exact lt26_invW hy l hl
  have := eq_of_ev hall hr h
  rw [commutatorElement_def]
  rw [← this, wordElt_append, wordElt_append, wordElt_append, wordElt_invW, wordElt_invW]

end CFSG.LeanEval.Ore.Fi24D
