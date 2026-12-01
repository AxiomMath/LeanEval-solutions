module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
public import LeanEval.Ore.Sporadic.Fi24D.ChkDefs

/-!
# Good3A C2B: generic criterion

`c2bAt_of_word`: a chain word `cw` such that `cw · word 2 · cw⁻¹` and `word i` agree (in both orders of
multiplication) on the six chain base points gives `C2BAt i`.  `c2bChk` is the Boolean form used
by `C2B1.lean`–`C2B3.lean` (`tools/c2b/` produces the words).
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

theorem c2bAt_of_word (i : Fin 108) (cw : List ℕ) (hcw : ∀ l ∈ cw, l < 26)
    (h : ∀ t < 6, evS ((cw ++ word 2 ++ invW cw) ++ word i).reverse cb[t]! =
      evS (word i ++ (cw ++ word 2 ++ invW cw)).reverse cb[t]!) : C2BAt i := by
  have hu : ∀ l ∈ cw ++ word 2 ++ invW cw, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hcw l hl
    · exact word_lt 2 l hl
    · exact lt26_invW hcw l hl
  have hA : ∀ l ∈ (cw ++ word 2 ++ invW cw) ++ word i, l < 26 := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hu l hl
    · exact word_lt i l hl
  have hB : ∀ l ∈ word i ++ (cw ++ word 2 ++ invW cw), l < 26 := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact word_lt i l hl
    · exact hu l hl
  have := eq_of_ev hA hB h
  refine ⟨wordElt cw, ?_⟩
  simp only [wordElt_append, wordElt_invW] at this
  have h2 : rep 2 = wordElt (word 2) := rfl
  have hi : rep i = wordElt (word i) := rfl
  unfold Commute SemiconjBy
  rw [h2, hi]
  exact this

/-- Boolean certificate for `c2bAt_of_word` -/
@[expose] noncomputable def c2bChk (i : Fin 108) (cw : List ℕ) : Bool :=
  cw.all (fun l => decide (l < 26)) &&
  (List.range 6).all (fun t =>
    evS ((cw ++ word 2 ++ invW cw) ++ word i).reverse cb[t]! ==
      evS (word i ++ (cw ++ word 2 ++ invW cw)).reverse cb[t]!)

theorem c2bAt_of_chk {i : Fin 108} {cw : List ℕ} (h : c2bChk i cw = true) : C2BAt i := by
  unfold c2bChk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine c2bAt_of_word i cw (fun l hl => by simpa using h1 l hl) ?_
  intro t ht
  simpa using h2 t (List.mem_range.2 ht)

end CFSG.LeanEval.Ore.M.Good3AData
