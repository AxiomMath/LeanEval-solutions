module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexTerminalFrontier

@[expose] public section

/-!
# Shallow orbit-pair relabelling certificates

For a prescribed image of the root, a conjugating map can be propagated as
a list of paired source/target orbit points.  The list never has more than
`n` entries, avoiding the deeply nested finite-set/vector reductions of the
general-purpose relabelling search.  Every resulting function is still
checked pointwise before it is accepted.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels
open Submission.Section7PermutationTransitivity

noncomputable section

def insertRelabelOrbitPair {n : ℕ}
    (pairs : List (Fin n × Fin n)) (pair : Fin n × Fin n) :
    List (Fin n × Fin n) :=
  if pairs.any fun old => decide (old.1 = pair.1) then pairs
  else pairs ++ [pair]

def expandRelabelOrbitPairs {n : ℕ}
    (source target : PermTriple n) (pairs : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  let successors := pairs.flatMap fun pair =>
    [(source.x pair.1, target.x pair.2),
      (source.y pair.1, target.y pair.2),
      (source.z pair.1, target.z pair.2)]
  successors.foldl insertRelabelOrbitPair pairs

def propagateRelabelOrbitPairs {n : ℕ}
    (source target : PermTriple n) :
    ℕ → List (Fin n × Fin n) → List (Fin n × Fin n)
  | 0, pairs => pairs
  | fuel + 1, pairs =>
      if pairs.length = n then pairs
      else propagateRelabelOrbitPairs source target fuel
        (expandRelabelOrbitPairs source target pairs)

def relabelOrbitPairCandidate {n : ℕ}
    (source target : PermTriple n) (root targetRoot : Fin n) :
    Fin n → Fin n := fun i =>
  let pairs := propagateRelabelOrbitPairs source target n [(root, targetRoot)]
  match pairs.find? fun pair => decide (pair.1 = i) with
  | some pair => pair.2
  | none => targetRoot

def relabelOrbitPairCandidates {n : ℕ} (root : Fin n)
    (source target : PermTriple n) : List (Fin n → Fin n) :=
  (List.finRange n).map fun targetRoot =>
    relabelOrbitPairCandidate source target root targetRoot

def hasOrbitPairRelabellingFast {n : ℕ} (root : Fin n)
    (source target : PermTriple n) : Bool :=
  (relabelOrbitPairCandidates root source target).any fun f =>
    decide (IsConjugatingFunctionFast f source target)

theorem conjugatingRelabelling_of_conjugatingFunctionFast {n : ℕ}
    (f : Fin n → Fin n) (source target : PermTriple n)
    (hf : IsConjugatingFunctionFast f source target) :
    ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rcases hf with ⟨hfnodup, hfx, hfy, hfz⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    exact List.inj_on_of_nodup_map hfnodup
      (by simp) (by simp) hij
  let e : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f hfinj.bijective_of_finite
  refine ⟨e, ?_⟩
  constructor
  · apply Equiv.ext
    intro i
    change e (source.x (e.symm i)) = target.x i
    calc
      e (source.x (e.symm i)) = target.x (e (e.symm i)) := by
        change f (source.x (e.symm i)) = target.x (f (e.symm i))
        exact hfx (e.symm i)
      _ = target.x i := by rw [e.apply_symm_apply]
  constructor
  · apply Equiv.ext
    intro i
    change e (source.y (e.symm i)) = target.y i
    calc
      e (source.y (e.symm i)) = target.y (e (e.symm i)) := by
        change f (source.y (e.symm i)) = target.y (f (e.symm i))
        exact hfy (e.symm i)
      _ = target.y i := by rw [e.apply_symm_apply]
  · apply Equiv.ext
    intro i
    change e (source.z (e.symm i)) = target.z i
    calc
      e (source.z (e.symm i)) = target.z (e (e.symm i)) := by
        change f (source.z (e.symm i)) = target.z (f (e.symm i))
        exact hfz (e.symm i)
      _ = target.z i := by rw [e.apply_symm_apply]

theorem exists_conjugatingRelabelling_of_hasOrbitPairRelabellingFast
    {n : ℕ} (root : Fin n) (source target : PermTriple n)
    (h : hasOrbitPairRelabellingFast root source target = true) :
    ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasOrbitPairRelabellingFast, List.any_eq_true] at h
  rcases h with ⟨f, _, hf⟩
  exact conjugatingRelabelling_of_conjugatingFunctionFast f source target
    (of_decide_eq_true hf)

def hasRecordedOrbitPairRelabellingFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  models.any fun target =>
    hasOrbitPairRelabellingFast root source target

theorem exists_recorded_conjugatingRelabelling_of_hasRecordedOrbitPairFast
    {n : ℕ} (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : hasRecordedOrbitPairRelabellingFast root source models = true) :
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasRecordedOrbitPairRelabellingFast, List.any_eq_true] at h
  rcases h with ⟨target, htarget, htargetcheck⟩
  exact ⟨target, htarget,
    exists_conjugatingRelabelling_of_hasOrbitPairRelabellingFast
      root source target htargetcheck⟩

def checkedOutcomeListOrbitPairFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  decide ((checkedOrbitList root source).length < n) ||
    hasRecordedOrbitPairRelabellingFast root source models

theorem outcome_of_checkedOutcomeListOrbitPairFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeListOrbitPairFast root source models = true) :
    IsProperInvariant source (checkedOrbit root source) ∨
      ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
        IsConjugatingRelabelling e source target := by
  rw [checkedOutcomeListOrbitPairFast, Bool.or_eq_true] at h
  rcases h with hcard | hrecorded
  · apply Or.inl
    apply isProperInvariant_checkedOrbit_of_card_lt root source
    exact lt_of_le_of_lt
      (checkedOrbit_card_le_checkedOrbitList_length root source)
      (of_decide_eq_true hcard)
  · exact Or.inr
      (exists_recorded_conjugatingRelabelling_of_hasRecordedOrbitPairFast
        root source models hrecorded)

end

end Submission.Section7LowIndexSearch
