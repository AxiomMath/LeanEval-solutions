module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12CentralizerRelabelling

@[expose] public section

/-!
# Hinted terminal-state checks for the degree-twelve explicit frontier

Agent Riemann, scratch (APR certificate compaction). `checkNormalFormTerminalStatesExplicitOutcome`
evaluates, for every pair of terminal frontier states, a disjunction whose last alternative searches
centralizer relabellings: for model B up to `6 · 24 · 81` candidate functions, for model A up to
`6 · 27 · 6`. The kernel spends most of its time in the failing part of that search.

Here a pair carries a hint naming one alternative of the disjunction: `0` the initial-cycle
invariant, `1` cube incompatibility, `2`, `3`, `4` the root-`x`-cycle, two-step and shallow orbit
invariants, and `5 + w` the relabelling witness with index `w`. Only the named alternative is
evaluated, with the original Boolean functions. The hints are untrusted data:
`checkHintB_sound`/`checkHintA_sound` show that a successful hinted test makes the original
disjunction true, and `explicitOutcomeB_of_hints`/`explicitOutcomeA_of_hints` give back the
original `checkNormalFormTerminalStatesExplicitOutcome … = true` for every hint table whose shape
matches the rows and candidates.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

/-! ### Hint tables -/

/-- `q c h` for the candidates `cs` and the hints `hs`, which must have the same length. -/
def rowHinted {β : Type*} (q : β → ℕ → Bool) : List β → List ℕ → Bool
  | [], [] => true
  | c :: cs, h :: hs => q c h && rowHinted q cs hs
  | _, _ => false

theorem rowHinted_sound {β : Type*} {q : β → ℕ → Bool} :
    ∀ {cs : List β} {hs : List ℕ}, rowHinted q cs hs = true → ∀ c ∈ cs, ∃ h, q c h = true
  | [], [], _, c, hc => absurd hc List.not_mem_nil
  | [], _ :: _, h, _, _ => absurd h Bool.false_ne_true
  | _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | c₀ :: cs, h₀ :: hs, h, c, hc => by
    have h' : (q c₀ h₀ && rowHinted q cs hs) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h₀, h'.1⟩
    · exact rowHinted_sound h'.2 c hc

/-- `p r c h` for all rows `rs`, all candidates `cs` and the hint table `hs` (one hint row per
row, one hint per candidate). -/
def allPairsHinted {α β : Type*} (p : α → β → ℕ → Bool) (cs : List β) :
    List α → List (List ℕ) → Bool
  | [], [] => true
  | r :: rs, h :: hs => rowHinted (p r) cs h && allPairsHinted p cs rs hs
  | _, _ => false

theorem allPairsHinted_sound {α β : Type*} {p : α → β → ℕ → Bool} {cs : List β} :
    ∀ {rs : List α} {hs : List (List ℕ)}, allPairsHinted p cs rs hs = true →
      ∀ r ∈ rs, ∀ c ∈ cs, ∃ h, p r c h = true
  | [], [], _, r, hr => absurd hr List.not_mem_nil
  | [], _ :: _, h, _, _ => absurd h Bool.false_ne_true
  | _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | r₀ :: rs, h₀ :: hs, h, r, hr => by
    have h' : (rowHinted (p r₀) cs h₀ && allPairsHinted p cs rs hs) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hr with rfl | hr
    · exact rowHinted_sound h'.1
    · exact allPairsHinted_sound h'.2 r hr

/-! ### Model B -/

/-- The test of one pair selected by the hint `h` (model B, root `0`). -/
def checkHintB (x : Equiv.Perm (Fin 12)) (row cand : InvolutionFrontierState 12) (h : ℕ) :
    Bool :=
  match h with
  | 0 => checkedDegreeTwelveInitialCycleInvariant ⟨x, row.value, cand.value⟩
  | 1 => !terminalCubeCompatibleB row.value cand.value
  | 2 => checkedRootXCycleInvariant 0 ⟨x, row.value, cand.value⟩
  | 3 => checkedRootTwoStepOrbitInvariant 0 ⟨x, row.value, cand.value⟩
  | 4 => checkedRootShallowOrbitInvariant 0 ⟨x, row.value, cand.value⟩
  | w + 5 =>
    match degreeTwelveFourCycleModels[w / 1944]?, fourBlockPermutations[(w / 81) % 24]?,
        fourBlockPhases[w % 81]? with
    | some t, some bp, some ph =>
      decide (IsConjugatingFunctionScreened (degreeTwelveBCentralizerFunction bp ph)
        ⟨x, row.value, cand.value⟩ t)
    | _, _, _ => false

theorem checkHintB_sound {x : Equiv.Perm (Fin 12)} {row cand : InvolutionFrontierState 12}
    {h : ℕ} (hc : checkHintB x row cand h = true) :
    (checkedDegreeTwelveInitialCycleInvariant ⟨x, row.value, cand.value⟩ ||
      (!terminalCubeCompatibleB row.value cand.value ||
        checkedOutcomeDegreeTwelveB 0 ⟨x, row.value, cand.value⟩)) = true := by
  match h, hc with
  | 0, hc => simp only [checkHintB] at hc; simp [hc]
  | 1, hc => simp only [checkHintB] at hc; simp [hc]
  | 2, hc => simp only [checkHintB] at hc; simp [checkedOutcomeDegreeTwelveB, hc]
  | 3, hc => simp only [checkHintB] at hc; simp [checkedOutcomeDegreeTwelveB, hc]
  | 4, hc => simp only [checkHintB] at hc; simp [checkedOutcomeDegreeTwelveB, hc]
  | w + 5, hc =>
    simp only [checkHintB] at hc
    rw [Bool.or_eq_true, Bool.or_eq_true]
    right; right
    unfold checkedOutcomeDegreeTwelveB
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    right; right; right; right
    rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true]
    cases ht : degreeTwelveFourCycleModels[w / 1944]? with
    | none => rw [ht] at hc; exact absurd hc Bool.false_ne_true
    | some t =>
      cases hb : fourBlockPermutations[(w / 81) % 24]? with
      | none => rw [ht, hb] at hc; exact absurd hc Bool.false_ne_true
      | some bp =>
        cases hp : fourBlockPhases[w % 81]? with
        | none => rw [ht, hb, hp] at hc; exact absurd hc Bool.false_ne_true
        | some ph =>
          rw [ht, hb, hp] at hc
          refine ⟨t, List.mem_of_getElem? ht, ?_⟩
          rw [hasDegreeTwelveBCentralizerRelabellingFast, checkedAnyOrbitPairBalanced_eq_any,
            List.any_eq_true]
          refine ⟨bp, List.mem_of_getElem? hb, ?_⟩
          rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true]
          exact ⟨ph, List.mem_of_getElem? hp, hc⟩

theorem explicitOutcomeB_of_hints (x : Equiv.Perm (Fin 12))
    (rows cands : List (InvolutionFrontierState 12)) (hs : List (List ℕ))
    (h : allPairsHinted (checkHintB x) cands rows hs = true) :
    checkNormalFormTerminalStatesExplicitOutcome x (checkedOutcomeDegreeTwelveB 0) rows cands =
      true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow cand hcand
  obtain ⟨k, hk⟩ := allPairsHinted_sound h row hrow cand hcand
  exact checkHintB_sound hk

/-! ### Model A -/

/-- The test of one pair selected by the hint `h` (model A, root `0`). -/
def checkHintA (x : Equiv.Perm (Fin 12)) (row cand : InvolutionFrontierState 12) (h : ℕ) :
    Bool :=
  match h with
  | 0 => checkedDegreeTwelveInitialCycleInvariant ⟨x, row.value, cand.value⟩
  | 1 => !terminalCubeCompatibleB row.value cand.value
  | 2 => checkedRootXCycleInvariant 0 ⟨x, row.value, cand.value⟩
  | 3 => checkedRootTwoStepOrbitInvariant 0 ⟨x, row.value, cand.value⟩
  | 4 => checkedRootShallowOrbitInvariant 0 ⟨x, row.value, cand.value⟩
  | w + 5 =>
    match threeBlockPermutations[w / 162]?, threeBlockPhases[(w / 6) % 27]?,
        threeBlockPermutations[w % 6]? with
    | some bp, some ph, some fp =>
      decide (IsConjugatingFunctionScreened (degreeTwelveACentralizerFunction bp ph fp)
        ⟨x, row.value, cand.value⟩ model12A)
    | _, _, _ => false

theorem checkHintA_sound {x : Equiv.Perm (Fin 12)} {row cand : InvolutionFrontierState 12}
    {h : ℕ} (hc : checkHintA x row cand h = true) :
    (checkedDegreeTwelveInitialCycleInvariant ⟨x, row.value, cand.value⟩ ||
      (!terminalCubeCompatibleB row.value cand.value ||
        checkedOutcomeDegreeTwelveA 0 ⟨x, row.value, cand.value⟩)) = true := by
  match h, hc with
  | 0, hc => simp only [checkHintA] at hc; simp [hc]
  | 1, hc => simp only [checkHintA] at hc; simp [hc]
  | 2, hc => simp only [checkHintA] at hc; simp [checkedOutcomeDegreeTwelveA, hc]
  | 3, hc => simp only [checkHintA] at hc; simp [checkedOutcomeDegreeTwelveA, hc]
  | 4, hc => simp only [checkHintA] at hc; simp [checkedOutcomeDegreeTwelveA, hc]
  | w + 5, hc =>
    simp only [checkHintA] at hc
    rw [Bool.or_eq_true, Bool.or_eq_true]
    right; right
    unfold checkedOutcomeDegreeTwelveA
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    right; right; right; right
    cases hb : threeBlockPermutations[w / 162]? with
    | none => rw [hb] at hc; exact absurd hc Bool.false_ne_true
    | some bp =>
      cases hp : threeBlockPhases[(w / 6) % 27]? with
      | none => rw [hb, hp] at hc; exact absurd hc Bool.false_ne_true
      | some ph =>
        cases hf : threeBlockPermutations[w % 6]? with
        | none => rw [hb, hp, hf] at hc; exact absurd hc Bool.false_ne_true
        | some fp =>
          rw [hb, hp, hf] at hc
          rw [hasDegreeTwelveACentralizerRelabellingFast, checkedAnyOrbitPairBalanced_eq_any,
            List.any_eq_true]
          refine ⟨bp, List.mem_of_getElem? hb, ?_⟩
          rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true]
          refine ⟨ph, List.mem_of_getElem? hp, ?_⟩
          rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true]
          exact ⟨fp, List.mem_of_getElem? hf, hc⟩

theorem explicitOutcomeA_of_hints (x : Equiv.Perm (Fin 12))
    (rows cands : List (InvolutionFrontierState 12)) (hs : List (List ℕ))
    (h : allPairsHinted (checkHintA x) cands rows hs = true) :
    checkNormalFormTerminalStatesExplicitOutcome x (checkedOutcomeDegreeTwelveA 0) rows cands =
      true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow cand hcand
  obtain ⟨k, hk⟩ := allPairsHinted_sound h row hrow cand hcand
  exact checkHintA_sound hk

end

end Submission.Section7LowIndexSearch
