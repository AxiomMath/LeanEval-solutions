module

public import LeanEval.Ore.Sporadic.HNW.Engine
public import LeanEval.Ore.Sporadic.HNFix.Word

/-!
# HN: from `JH` words over `abg` to `wordPerm` words in the permutation model `PH`

`wordPerm w` (letters `0 = a0, 1 = a0⁻¹, 2 = a1, 3 = a1⁻¹`) is the image under `jEquivP` of
`evalWord abg (w.map cv)`, where `cv` sends the four letters to `1, 1, 2, -2` (`aJ` is an involution).
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN Ore.HNFix

@[expose] def cv : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | _ => -2

theorem aJ_inv : aJ⁻¹ = aJ :=
  (PR.unique PR_A (PR_inv_of_check PR_A PR_A.1 (by unfold mul pA; decide +kernel))).symm

theorem letter_bridge (l : ℕ) (hl : l < 4) :
    ((jEquivP (letterVal HNData.abg (cv l)) : PH) : Equiv.Perm X) = letter l := by
  have h0 : ((jEquivP aJ : PH) : Equiv.Perm X) = a0 := rfl
  have h1 : ((jEquivP bJ : PH) : Equiv.Perm X) = a1 := rfl
  have ha : (HNData.abg 0) = aJ := rfl
  have hb : (HNData.abg 1) = bJ := rfl
  interval_cases l
  · simp [cv, letterVal, letter, ha, h0]
  · have : letterVal HNData.abg (cv 1) = aJ := by simp [cv, letterVal, ha]
    rw [this, letter, h0]
    have hi : (a0 : Equiv.Perm X)⁻¹ = a0 := by
      have := congrArg (fun g : JH => ((jEquivP g : PH) : Equiv.Perm X)) aJ_inv
      simpa [h0] using this
    exact hi.symm
  · simp [cv, letterVal, letter, hb, h1]
  · simp [cv, letterVal, letter, hb, h1]

theorem eval_bridge (w : List ℕ) (hw : ∀ l ∈ w, l < 4) :
    ((jEquivP (evalWord HNData.abg (w.map cv)) : PH) : Equiv.Perm X) = wordPerm w := by
  induction w with
  | nil => simp [evalWord, wordPerm]
  | cons l w ih =>
    have ih' := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    simp only [List.map_cons, evalWord_cons, map_mul, Subgroup.coe_mul, wordPerm, List.prod_cons] at *
    rw [letter_bridge l (hw l (List.mem_cons_self ..)), ih']

/-- a `JH` commutator over the word `w.map cv` gives a `PH` commutator whose underlying permutation
is `wordPerm w`. -/
theorem comm_bridge (w : List ℕ) (hw : ∀ l ∈ w, l < 4)
    (h : evalWord HNData.abg (w.map cv) ∈ commutatorSet JH) :
    ∃ g ∈ commutatorSet PH, (g : Equiv.Perm X) = wordPerm w := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨jEquivP (evalWord HNData.abg (w.map cv)), ⟨jEquivP a, jEquivP b, ?_⟩, eval_bridge w hw⟩
  rw [← hab]; simp [commutatorElement_def]

end CFSG.LeanEval.Ore.HNW
