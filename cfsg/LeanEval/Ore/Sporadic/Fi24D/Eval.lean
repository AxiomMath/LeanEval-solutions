module

public import LeanEval.Ore.Sporadic.Fi24D.Words
public import Certificates.Kernel.Sporadic.Fi24OrbL.Bridge
public import LeanEval.Ore.Sporadic.Fi24.FixCount

/-!
# Fi24-D: cheap evaluation of letter words on points, via the corpus Benes letter tables

`evW w x` applies the letters of `w` (rightmost first) to the point `x` through the corpus letter networks
`LN NW`; `idx_wordElt_ev` says `idx 306936 (wordElt w) x = evW w x`.  Group identities in `J` follow from
agreement on the six chain base points (`eq_of_base`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the six chain base points -/
@[expose] def cb : List ℕ := [0, 305530, 5604, 221549, 266275, 186844]

/-- apply the letters of `w` to the point `x` (rightmost first) through the letter networks -/
@[expose] noncomputable def evW (w : List ℕ) (x : ℕ) : ℕ := w.foldr (fun l y => LN NW l y) x

/-- strict version for kernel evaluation: processes `r` left to right, forcing each intermediate point.
`evS w.reverse = evW w` (see `evS_reverse`). -/
@[expose] noncomputable def evS : List ℕ → ℕ → ℕ
  | [], x => x
  | l :: r, x => if LN NW l x < 306936 then evS r (LN NW l x) else 0

/-- Evaluation of a concatenated word applies the first word then the second, and stays below `306936`. -/
theorem evS_append (a b : List ℕ) (ha : ∀ l ∈ a, l < 26) :
    ∀ x < 306936, evS (a ++ b) x = evS b (evS a x) ∧ evS a x < 306936 := by
  induction a with
  | nil => intro x hx; exact ⟨rfl, hx⟩
  | cons l a ih =>
    intro x hx
    have hl : l < 26 := ha l List.mem_cons_self
    have hv : LN NW l x < 306936 := LN_lt_N hl hx
    obtain ⟨h1, h2⟩ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (LN NW l x) hv
    have e : ∀ r : List ℕ, evS (l :: r) x = evS r (LN NW l x) := fun r => by
      show (if LN NW l x < 306936 then evS r (LN NW l x) else 0) = _
      rw [if_pos hv]
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, e, e, h1]
    · rw [e]; exact h2

/-- Evaluating the reversed word with `evS` agrees with `evW` on the word. -/
theorem evS_reverse (w : List ℕ) (hw : ∀ l ∈ w, l < 26) :
    ∀ x < 306936, evS w.reverse x = evW w x := by
  induction w with
  | nil => intro x hx; rfl
  | cons l w ih =>
    intro x hx
    have hl : l < 26 := hw l List.mem_cons_self
    have hw' : ∀ z ∈ w, z < 26 := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    have hr : ∀ z ∈ w.reverse, z < 26 := fun z hz => hw' z (List.mem_reverse.1 hz)
    obtain ⟨h1, h2⟩ := evS_append w.reverse [l] hr x hx
    have hv : LN NW l (evS w.reverse x) < 306936 := LN_lt_N hl h2
    have e1 : evS [l] (evS w.reverse x) = LN NW l (evS w.reverse x) := by
      show (if LN NW l (evS w.reverse x) < 306936 then evS [] (LN NW l (evS w.reverse x)) else 0) = _
      rw [if_pos hv]; rfl
    rw [List.reverse_cons, h1, e1, ih hw' x hx]
    exact List.foldr_cons.symm

/-- The corpus word application `apWord` agrees with `evW` and stays below `306936`. -/
theorem apWord_ev (w : List ℕ) (hw : ∀ l ∈ w, l < 26) :
    ∀ x < 306936, apWord CFSG.Sporadic.Fi24.letters w x = evW w x ∧ evW w x < 306936 := by
  induction w with
  | nil => intro x hx; exact ⟨rfl, hx⟩
  | cons l w ih =>
    intro x hx
    have hl : l < 26 := hw l List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)) x hx
    have e2 : apWord CFSG.Sporadic.Fi24.letters (l :: w) x =
        ap CFSG.Sporadic.Fi24.letters[l]! (apWord CFSG.Sporadic.Fi24.letters w x) := by
      unfold apWord
      exact List.foldr_cons
    have e3 : evW (l :: w) x = LN NW l (evW w x) := List.foldr_cons
    refine ⟨?_, ?_⟩
    · rw [e2, e3, h1]; exact letters_LN l hl _ h2
    · rw [e3]; exact LN_lt_N hl h2

/-- The index action of `wordElt w` on a point `x < 306936` is `evW w x`. -/
theorem idx_wordElt_ev (w : List ℕ) (hw : ∀ l ∈ w, l < 26) (x : ℕ) (hx : x < 306936) :
    idx 306936 (wordElt w) x = evW w x := by
  have hw' : ∀ z ∈ w, z < (CFSG.Sporadic.Fi24.letters).size := by
    intro z hz
    rw [letters_size_eq]
    exact hw z hz
  rw [idx_wordElt w hw' x hx]
  exact (apWord_ev w hw x hx).1

end CFSG.LeanEval.Ore.Fi24D
