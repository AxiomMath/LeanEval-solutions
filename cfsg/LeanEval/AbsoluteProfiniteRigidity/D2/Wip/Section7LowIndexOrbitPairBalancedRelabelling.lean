module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

/-! Balanced evaluation of the finite target-root disjunction. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

def checkedAnyBalancedAux {α : Type*} (p : α → Bool) :
    ℕ → List α → Bool
  | _, [] => false
  | _, [a] => p a
  | 0, l => l.any p
  | fuel + 1, l =>
      let cut := l.length / 2
      checkedAnyBalancedAux p fuel (l.take cut) ||
        checkedAnyBalancedAux p fuel (l.drop cut)

private theorem checkedAnyBalancedAux_eq_any {α : Type*}
    (p : α → Bool) (fuel : ℕ) (l : List α) :
    checkedAnyBalancedAux p fuel l = l.any p := by
  induction fuel generalizing l with
  | zero =>
      cases l with
      | nil => rfl
      | cons a l =>
          cases l with
          | nil => simp [checkedAnyBalancedAux]
          | cons b l => simp only [checkedAnyBalancedAux]
  | succ fuel ih =>
      cases l with
      | nil => rfl
      | cons a l =>
          cases l with
          | nil => simp [checkedAnyBalancedAux]
          | cons b l =>
              simp only [checkedAnyBalancedAux]
              rw [ih, ih, ← List.any_append, List.take_append_drop]

def checkedAnyOrbitPairBalanced {α : Type*} (l : List α)
    (p : α → Bool) : Bool :=
  checkedAnyBalancedAux p 16 l

theorem checkedAnyOrbitPairBalanced_eq_any {α : Type*} (l : List α)
    (p : α → Bool) : checkedAnyOrbitPairBalanced l p = l.any p :=
  checkedAnyBalancedAux_eq_any p 16 l

def hasOrbitPairRelabellingBalancedFast {n : ℕ} (root : Fin n)
    (source target : PermTriple n) : Bool :=
  checkedAnyOrbitPairBalanced
    (relabelOrbitPairCandidates root source target) fun f =>
    decide (IsConjugatingFunctionFast f source target)

theorem hasOrbitPairRelabellingBalancedFast_eq {n : ℕ}
    (root : Fin n) (source target : PermTriple n) :
    hasOrbitPairRelabellingBalancedFast root source target =
      hasOrbitPairRelabellingFast root source target := by
  simp only [hasOrbitPairRelabellingBalancedFast,
    hasOrbitPairRelabellingFast, checkedAnyOrbitPairBalanced_eq_any]

def hasRecordedOrbitPairRelabellingBalancedFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) : Bool :=
  checkedAnyOrbitPairBalanced models fun target =>
    hasOrbitPairRelabellingBalancedFast root source target

theorem hasRecordedOrbitPairRelabellingBalancedFast_eq {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) :
    hasRecordedOrbitPairRelabellingBalancedFast root source models =
      hasRecordedOrbitPairRelabellingFast root source models := by
  simp only [hasRecordedOrbitPairRelabellingBalancedFast,
    hasRecordedOrbitPairRelabellingFast,
    checkedAnyOrbitPairBalanced_eq_any,
    hasOrbitPairRelabellingBalancedFast_eq]

def checkedOutcomeListOrbitPairBalancedFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) : Bool :=
  decide ((checkedOrbitList root source).length < n) ||
    hasRecordedOrbitPairRelabellingBalancedFast root source models

theorem checkedOutcomeListOrbitPairBalancedFast_eq {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) :
    checkedOutcomeListOrbitPairBalancedFast root source models =
      checkedOutcomeListOrbitPairFast root source models := by
  simp only [checkedOutcomeListOrbitPairBalancedFast,
    checkedOutcomeListOrbitPairFast,
    hasRecordedOrbitPairRelabellingBalancedFast_eq]

def checkNormalFormRowsOrbitPairBalanced {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeListOrbitPairBalancedFast root ⟨x, y, z⟩ models

theorem checkNormalFormRowsOrbitPairBalanced_eq {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsOrbitPairBalanced root x rows candidates models =
      checkNormalFormRowsOrbitPair root x rows candidates models := by
  simp only [checkNormalFormRowsOrbitPairBalanced,
    checkNormalFormRowsOrbitPair,
    checkedOutcomeListOrbitPairBalancedFast_eq]

def checkedOutcomeSetOrbitPairBalancedFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) : Bool :=
  decide ((checkedOrbit root source).card < n) ||
    hasRecordedOrbitPairRelabellingBalancedFast root source models

def checkNormalFormRowsSetOrbitPairBalanced {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeSetOrbitPairBalancedFast root ⟨x, y, z⟩ models

end

end Submission.Section7LowIndexSearch
