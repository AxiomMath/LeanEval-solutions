module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import LeanEval.Ore.Sporadic.Fi24D.Words

/-!
# Fi24' × CertKitBig: moving a centraliser bound along a conjugacy of class representatives

`cent_le_of_conj_words`: if `wordElt nw = x · wordElt rw · x⁻¹` (checked on the six chain base points through
`evS`), a bound for the centraliser of `wordElt rw` is a bound for the centraliser of `wordElt nw`.
Used to transfer the bounds proved for the search words (`C<n>_rw`) to Fi24-D's representatives `rep i`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem cent_le_of_conj_words (rw xw nw : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hx : ∀ l ∈ xw, l < 26)
    (hn : ∀ l ∈ nw, l < 26)
    (h : ∀ t < 6, evS (xw ++ rw ++ invW xw).reverse cb[t]! = evS nw.reverse cb[t]!) {c : ℕ}
    (hc : Nat.card (Subgroup.centralizer ({wordElt rw} : Set J)) ≤ c) :
    Nat.card (Subgroup.centralizer ({wordElt nw} : Set J)) ≤ c := by
  have hw : ∀ l ∈ xw ++ rw ++ invW xw, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hx l hl
    · exact hr l hl
    · exact lt26_invW hx l hl
  have e : wordElt (xw ++ rw ++ invW xw) = wordElt nw := eq_of_ev hw hn h
  rw [wordElt_append, wordElt_append, wordElt_invW] at e
  rw [← e]
  have key := card_centralizer_conj_le (wordElt xw)⁻¹ (wordElt xw * wordElt rw * (wordElt xw)⁻¹)
  have e2 : (wordElt xw)⁻¹ * (wordElt xw * wordElt rw * (wordElt xw)⁻¹) * ((wordElt xw)⁻¹)⁻¹ =
      wordElt rw := by group
  rw [e2] at key
  exact key.trans hc

/-- Fi24-D's representative words (rows `46 = 12j`, `78 = 24d`, `85 = 27c`) -/
@[expose] def W12j : List ℕ := [18, 21, 25, 11, 16, 17, 6, 13, 2, 18, 8, 18]
@[expose] def W24d : List ℕ := [1, 9, 24, 21]
@[expose] def W27c : List ℕ := [8, 13, 16, 1, 15, 0, 14]

/-- the search words used for the proved bounds -/
@[expose] def R12j : List ℕ := [23, 1, 16, 2, 25, 8, 20, 3, 23, 1, 16, 2, 25, 8, 20, 3]
@[expose] def R24d : List ℕ := [23, 1, 16, 2, 25, 8, 20, 3]
@[expose] def R27c : List ℕ := [1, 1, 20, 2, 16, 15, 16, 11]

/-- conjugators in the 26 letters (GAP `RepresentativeAction`), `x · R · x⁻¹ = W` -/
@[expose] def X12j : List ℕ := [21, 13, 21, 3, 13, 0, 7, 5, 7, 5, 7, 7, 7, 5, 7, 5, 7, 7, 7, 5, 7, 7, 7, 5, 7, 5, 11, 11, 9, 9, 11, 11, 9, 9, 9, 11, 9, 9, 11, 11, 11, 11, 13, 13, 15, 15, 15, 13, 15, 13, 13, 13, 15, 15, 15, 15, 12, 19, 17, 12, 20, 25]
@[expose] def X27c : List ℕ := [20, 25, 13, 17, 12, 16, 24, 18, 16, 20, 24, 12, 12, 12, 14, 14, 12, 14, 14, 12, 14, 12, 14, 14, 12, 14, 12, 14, 12, 10, 8, 8, 8, 10, 8, 8, 10, 10, 8, 8, 10, 10, 4, 6, 6, 4, 4, 6, 6, 4, 4, 6, 6, 4, 4, 6, 4, 6, 4, 4, 6, 6, 6, 4, 1, 20, 2, 12, 14, 6]
@[expose] def X24d : List ℕ := [1, 5, 25, 11, 7, 0, 7, 5, 5, 7, 5, 7, 5, 5, 7, 7, 7, 7, 7, 7, 5, 7, 7, 5, 11, 9, 11, 9, 11, 9, 9, 11, 9, 9, 11, 11, 9, 11, 9, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 15, 13, 15, 13, 15, 15, 15, 13, 13, 15, 13, 23, 17, 12, 24, 21]

theorem X12j_chk : ∀ t < 6, evS (X12j ++ R12j ++ invW X12j).reverse cb[t]! = evS W12j.reverse cb[t]! := by
  intro t ht; interval_cases t <;> decide +kernel
theorem X27c_chk : ∀ t < 6, evS (X27c ++ R27c ++ invW X27c).reverse cb[t]! = evS W27c.reverse cb[t]! := by
  intro t ht; interval_cases t <;> decide +kernel
theorem X24d_chk : ∀ t < 6, evS (X24d ++ R24d ++ invW X24d).reverse cb[t]! = evS W24d.reverse cb[t]! := by
  intro t ht; interval_cases t <;> decide +kernel

theorem lt26_12j : (∀ l ∈ R12j, l < 26) ∧ (∀ l ∈ X12j, l < 26) ∧ (∀ l ∈ W12j, l < 26) := by decide +kernel
theorem lt26_27c : (∀ l ∈ R27c, l < 26) ∧ (∀ l ∈ X27c, l < 26) ∧ (∀ l ∈ W27c, l < 26) := by decide +kernel
theorem lt26_24d : (∀ l ∈ R24d, l < 26) ∧ (∀ l ∈ X24d, l < 26) ∧ (∀ l ∈ W24d, l < 26) := by decide +kernel

/-- Fi24-D's `rep` of the three classes is the word `W` -/
theorem rep_12j : CFSG.LeanEval.Ore.Fi24D.rep ⟨46, by norm_num⟩ = wordElt W12j := by
  show wordElt (CFSG.LeanEval.Ore.Fi24D.wordL.getD 46 []) = _
  rw [show CFSG.LeanEval.Ore.Fi24D.wordL.getD 46 [] = W12j by decide +kernel]
theorem rep_27c : CFSG.LeanEval.Ore.Fi24D.rep ⟨85, by norm_num⟩ = wordElt W27c := by
  show wordElt (CFSG.LeanEval.Ore.Fi24D.wordL.getD 85 []) = _
  rw [show CFSG.LeanEval.Ore.Fi24D.wordL.getD 85 [] = W27c by decide +kernel]
theorem rep_24d : CFSG.LeanEval.Ore.Fi24D.rep ⟨78, by norm_num⟩ = wordElt W24d := by
  show wordElt (CFSG.LeanEval.Ore.Fi24D.wordL.getD 78 []) = _
  rw [show CFSG.LeanEval.Ore.Fi24D.wordL.getD 78 [] = W24d by decide +kernel]

theorem cenT_12j : CFSG.LeanEval.Ore.Fi24D.cenT ⟨46, by norm_num⟩ = 864 := by decide +kernel
theorem cenT_27c : CFSG.LeanEval.Ore.Fi24D.cenT ⟨85, by norm_num⟩ = 81 := by decide +kernel

/-- transfer lemmas (the bounds for `wordElt R<n>` come from the class files) -/
theorem cent_rep_12j_of (h : Nat.card (Subgroup.centralizer ({wordElt R12j} : Set J)) ≤ 864) :
    Nat.card (Subgroup.centralizer ({CFSG.LeanEval.Ore.Fi24D.rep ⟨46, by norm_num⟩} : Set J)) ≤
      CFSG.LeanEval.Ore.Fi24D.cenT ⟨46, by norm_num⟩ := by
  rw [rep_12j, cenT_12j]
  exact cent_le_of_conj_words R12j X12j W12j lt26_12j.1 lt26_12j.2.1 lt26_12j.2.2 X12j_chk h

theorem cent_rep_27c_of (h : Nat.card (Subgroup.centralizer ({wordElt R27c} : Set J)) ≤ 81) :
    Nat.card (Subgroup.centralizer ({CFSG.LeanEval.Ore.Fi24D.rep ⟨85, by norm_num⟩} : Set J)) ≤
      CFSG.LeanEval.Ore.Fi24D.cenT ⟨85, by norm_num⟩ := by
  rw [rep_27c, cenT_27c]
  exact cent_le_of_conj_words R27c X27c W27c lt26_27c.1 lt26_27c.2.1 lt26_27c.2.2 X27c_chk h

theorem cent_rep_24d_of {c : ℕ} (h : Nat.card (Subgroup.centralizer ({wordElt R24d} : Set J)) ≤ c) :
    Nat.card (Subgroup.centralizer ({CFSG.LeanEval.Ore.Fi24D.rep ⟨78, by norm_num⟩} : Set J)) ≤ c := by
  rw [rep_24d]
  exact cent_le_of_conj_words R24d X24d W24d lt26_24d.1 lt26_24d.2.1 lt26_24d.2.2 X24d_chk h

end CFSG.LeanEval.Ore.Fi24S
