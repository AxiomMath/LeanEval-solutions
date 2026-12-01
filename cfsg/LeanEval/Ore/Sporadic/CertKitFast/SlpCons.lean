module

public import LeanEval.Ore.Sporadic.CertKitFast.Data

/-!
# CertKitFast: a cons-based evaluation of the straight-line program

`slpEval` appends at the end of a list, so a kernel evaluation that touches one late node pays
quadratically for the nested appends.  `slpEvalC` conses at the front (reversed list); the two agree.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {n : ℕ}

/-- Look up node `i` in the reversed list `R` of length `len`. -/
@[expose] def revGet (R : List (ℕ × ℕ)) (len i : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  if i < len then R.getD (len - 1 - i) d else d

@[expose] def slpStepC (E : Enc n) (R : List (ℕ × ℕ)) (len : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let a := revGet R len s.2.1 (E.idC, E.idC)
  let b := revGet R len s.2.2 (E.idC, E.idC)
  if s.1 = 0 then (E.mc a.1 b.1, E.mc b.2 a.2) else (a.2, a.1)

@[expose] def slpEvalC (E : Enc n) (R : List (ℕ × ℕ)) (len : ℕ) :
    List (ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [] => R
  | s :: p => slpEvalC E (slpStepC E R len s :: R) (len + 1) p

theorem revGet_reverse (L : List (ℕ × ℕ)) (i : ℕ) (d : ℕ × ℕ) :
    revGet L.reverse L.length i d = L.getD i d := by
  unfold revGet
  by_cases h : i < L.length
  · rw [if_pos h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega)]
    congr 2
    omega
  · rw [if_neg h]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ i)]

theorem slpStepC_reverse (E : Enc n) (L : List (ℕ × ℕ)) (s : ℕ × ℕ × ℕ) :
    slpStepC E L.reverse L.length s = slpStep E L s := by
  unfold slpStepC slpStep
  rw [revGet_reverse, revGet_reverse]

theorem slpEvalC_eq (E : Enc n) (prog : List (ℕ × ℕ × ℕ)) :
    ∀ L : List (ℕ × ℕ), (slpEvalC E L.reverse L.length prog).reverse = slpEval E L prog := by
  induction prog with
  | nil => intro L; simp [slpEvalC, slpEval]
  | cons s p ih =>
    intro L
    have h := ih (L ++ [slpStep E L s])
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.length_append, List.length_singleton] at h
    unfold slpEvalC slpEval
    simp only [List.foldl_cons]
    rw [slpStepC_reverse]
    exact h

end CFSG.LeanEval.Ore.CertKitFast
