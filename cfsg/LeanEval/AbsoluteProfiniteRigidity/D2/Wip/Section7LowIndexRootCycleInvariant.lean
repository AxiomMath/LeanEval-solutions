module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairBalancedRelabelling

@[expose] public section

/-!
# Three-point root-cycle invariant certificates

For the normalized order-three generator, many rejected low-index candidates
already preserve the three points in the generator cycle through the root.
Checking that small set directly avoids replaying a full bounded orbit closure.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels
open Submission.Section7InvolutionMatching

noncomputable section

def rootXCycleList {n : ℕ} (root : Fin n)
    (source : PermTriple n) : List (Fin n) :=
  [root, source.x root, source.x (source.x root)]

def rootXCycleSet {n : ℕ} (root : Fin n)
    (source : PermTriple n) : Finset (Fin n) :=
  (rootXCycleList root source).toFinset

def mapsCycleListB {n : ℕ} (p : Equiv.Perm (Fin n))
    (l : List (Fin n)) : Bool :=
  checkedAllBalanced l fun i => decide (p i ∈ l)

theorem mapsCycleListB_eq_true_iff {n : ℕ}
    (p : Equiv.Perm (Fin n)) (l : List (Fin n)) :
    mapsCycleListB p l = true ↔ ∀ i ∈ l, p i ∈ l := by
  simp only [mapsCycleListB, checkedAllBalanced_eq_all,
    List.all_eq_true, decide_eq_true_eq]

private theorem perm_mem_iff_of_mapsCycleListB {n : ℕ}
    (p : Equiv.Perm (Fin n)) (l : List (Fin n))
    (h : mapsCycleListB p l = true) (i : Fin n) :
    p i ∈ l.toFinset ↔ i ∈ l.toFinset := by
  have hmap : ∀ j ∈ l.toFinset, p j ∈ l.toFinset :=
      fun j hj => by
        simp only [List.mem_toFinset] at hj ⊢
        exact (mapsCycleListB_eq_true_iff p l).mp h j hj
  constructor
  · intro hpi
    have hi := Equiv.Perm.perm_symm_on_of_perm_on_finset
      (f := p) (s := l.toFinset) hmap hpi
    simpa using hi
  · exact hmap i

def checkedRootXCycleInvariant {n : ℕ} (root : Fin n)
    (source : PermTriple n) : Bool :=
  let l := rootXCycleList root source
  decide (l.toFinset.card < n) &&
    mapsCycleListB source.x l &&
    mapsCycleListB source.y l &&
    mapsCycleListB source.z l

theorem isProperInvariant_rootXCycleSet_of_checked {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (h : checkedRootXCycleInvariant root source = true) :
    IsProperInvariant source (rootXCycleSet root source) := by
  let S := rootXCycleSet root source
  let l := rootXCycleList root source
  have hs :
      (decide (l.toFinset.card < n) &&
        mapsCycleListB source.x l &&
        mapsCycleListB source.y l &&
        mapsCycleListB source.z l) = true := by
    simpa only [checkedRootXCycleInvariant] using h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨⟨⟨hcard, hsx⟩, hsy⟩, hsz⟩
  have hproper : ∃ i : Fin n, i ∉ S := by
    have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
      simpa [S, rootXCycleSet, l] using (of_decide_eq_true hcard)
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, hi⟩
  refine ⟨⟨root, by simp [S, rootXCycleSet, rootXCycleList]⟩,
    hproper, ?_, ?_, ?_⟩
  · simpa [S, rootXCycleSet, l] using
      (perm_mem_iff_of_mapsCycleListB source.x l hsx)
  · simpa [S, rootXCycleSet, l] using
      (perm_mem_iff_of_mapsCycleListB source.y l hsy)
  · simpa [S, rootXCycleSet, l] using
      (perm_mem_iff_of_mapsCycleListB source.z l hsz)

def checkedListInvariant {n : ℕ} (source : PermTriple n)
    (l : List (Fin n)) : Bool :=
  !l.isEmpty &&
    decide (l.toFinset.card < n) &&
    mapsCycleListB source.x l &&
    mapsCycleListB source.y l &&
    mapsCycleListB source.z l

theorem isProperInvariant_toFinset_of_checkedListInvariant {n : ℕ}
    (source : PermTriple n) (l : List (Fin n))
    (h : checkedListInvariant source l = true) :
    IsProperInvariant source l.toFinset := by
  rw [checkedListInvariant, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hnonempty, hcard⟩, hsx⟩, hsy⟩, hsz⟩
  have hnonemptyset : l.toFinset.Nonempty := by
    cases l with
    | nil => simp at hnonempty
    | cons a l => exact ⟨a, by simp⟩
  have hproper : ∃ i : Fin n, i ∉ l.toFinset := by
    have hlt : l.toFinset.card <
        (Finset.univ : Finset (Fin n)).card := by
      simpa using (of_decide_eq_true hcard)
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, hi⟩
  exact ⟨hnonemptyset, hproper,
    perm_mem_iff_of_mapsCycleListB source.x l hsx,
    perm_mem_iff_of_mapsCycleListB source.y l hsy,
    perm_mem_iff_of_mapsCycleListB source.z l hsz⟩

def rootShallowOrbitList {n : ℕ} (root : Fin n)
    (source : PermTriple n) : List (Fin n) :=
  expandOrbitList source
    (expandOrbitList source
      (expandOrbitList source
        (expandOrbitList source
          (expandOrbitList source
            (expandOrbitList source [root])))))

def checkedRootShallowOrbitInvariant {n : ℕ} (root : Fin n)
    (source : PermTriple n) : Bool :=
  checkedListInvariant source (rootShallowOrbitList root source)

theorem isProperInvariant_rootShallowOrbit_of_checked {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (h : checkedRootShallowOrbitInvariant root source = true) :
    IsProperInvariant source
      (rootShallowOrbitList root source).toFinset := by
  exact isProperInvariant_toFinset_of_checkedListInvariant source
    (rootShallowOrbitList root source) h

def checkedOutcomeShallowOrbitPairBalancedFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) : Bool :=
  checkedRootShallowOrbitInvariant root source ||
    hasRecordedOrbitPairRelabellingBalancedFast root source models

theorem normalFormLogicalOutcome_of_checkedOutcomeShallowOrbit {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeShallowOrbitPairBalancedFast
      root source models = true) :
    NormalFormLogicalOutcome source models := by
  rw [checkedOutcomeShallowOrbitPairBalancedFast, Bool.or_eq_true] at h
  rcases h with hinvariant | hrecorded
  · exact Or.inl ⟨(rootShallowOrbitList root source).toFinset,
      isProperInvariant_rootShallowOrbit_of_checked root source hinvariant⟩
  · apply Or.inr
    apply exists_recorded_conjugatingRelabelling_of_hasRecordedOrbitPairFast
      root source models
    rw [← hasRecordedOrbitPairRelabellingBalancedFast_eq]
    exact hrecorded

def checkNormalFormRowsShallowOrbitPairBalanced {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeShallowOrbitPairBalancedFast root ⟨x, y, z⟩ models

theorem checkNormalFormRowsShallowOrbitPairBalanced_eq_true_iff
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsShallowOrbitPairBalanced
        root x rows candidates models = true ↔
      ∀ y ∈ rows, ∀ z ∈ candidates,
        (!decide ((y * z) ^ 3 = 1) ||
          checkedOutcomeShallowOrbitPairBalancedFast
            root ⟨x, y, z⟩ models) = true := by
  simp only [checkNormalFormRowsShallowOrbitPairBalanced,
    checkedAllBalanced_eq_all, List.all_eq_true]

theorem checkNormalFormRowsShallowOrbitPairBalanced_eq_true_of_split
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) (rowSplit candidateSplit : ℕ)
    (h00 : checkNormalFormRowsShallowOrbitPairBalanced root x
      (rows.take rowSplit) (candidates.take candidateSplit) models = true)
    (h01 : checkNormalFormRowsShallowOrbitPairBalanced root x
      (rows.take rowSplit) (candidates.drop candidateSplit) models = true)
    (h10 : checkNormalFormRowsShallowOrbitPairBalanced root x
      (rows.drop rowSplit) (candidates.take candidateSplit) models = true)
    (h11 : checkNormalFormRowsShallowOrbitPairBalanced root x
      (rows.drop rowSplit) (candidates.drop candidateSplit) models = true) :
    checkNormalFormRowsShallowOrbitPairBalanced root x rows candidates
      models = true := by
  rw [checkNormalFormRowsShallowOrbitPairBalanced_eq_true_iff]
  intro y hy z hz
  have hy' : y ∈ rows.take rowSplit ∨ y ∈ rows.drop rowSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hy
  have hz' : z ∈ candidates.take candidateSplit ∨
      z ∈ candidates.drop candidateSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hz
  rcases hy' with hyTake | hyDrop <;>
    rcases hz' with hzTake | hzDrop
  · exact (checkNormalFormRowsShallowOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h00 y hyTake z hzTake
  · exact (checkNormalFormRowsShallowOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h01 y hyTake z hzDrop
  · exact (checkNormalFormRowsShallowOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h10 y hyDrop z hzTake
  · exact (checkNormalFormRowsShallowOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h11 y hyDrop z hzDrop

def checkedOutcomeRootCycleOrbitPairBalancedFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) : Bool :=
  checkedRootXCycleInvariant root source ||
    hasRecordedOrbitPairRelabellingBalancedFast root source models

theorem normalFormLogicalOutcome_of_checkedOutcomeRootCycle {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeRootCycleOrbitPairBalancedFast
      root source models = true) :
    NormalFormLogicalOutcome source models := by
  rw [checkedOutcomeRootCycleOrbitPairBalancedFast,
    Bool.or_eq_true] at h
  rcases h with hinvariant | hrecorded
  · exact Or.inl ⟨rootXCycleSet root source,
      isProperInvariant_rootXCycleSet_of_checked root source hinvariant⟩
  · apply Or.inr
    apply exists_recorded_conjugatingRelabelling_of_hasRecordedOrbitPairFast
      root source models
    rw [← hasRecordedOrbitPairRelabellingBalancedFast_eq]
    exact hrecorded

def checkNormalFormRowsRootCycleOrbitPairBalanced {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeRootCycleOrbitPairBalancedFast
          root ⟨x, y, z⟩ models

theorem checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsRootCycleOrbitPairBalanced
        root x rows candidates models = true ↔
      ∀ y ∈ rows, ∀ z ∈ candidates,
        (!decide ((y * z) ^ 3 = 1) ||
          checkedOutcomeRootCycleOrbitPairBalancedFast
            root ⟨x, y, z⟩ models) = true := by
  simp only [checkNormalFormRowsRootCycleOrbitPairBalanced,
    checkedAllBalanced_eq_all, List.all_eq_true]

theorem checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_of_split
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) (rowSplit candidateSplit : ℕ)
    (h00 : checkNormalFormRowsRootCycleOrbitPairBalanced root x
      (rows.take rowSplit) (candidates.take candidateSplit) models = true)
    (h01 : checkNormalFormRowsRootCycleOrbitPairBalanced root x
      (rows.take rowSplit) (candidates.drop candidateSplit) models = true)
    (h10 : checkNormalFormRowsRootCycleOrbitPairBalanced root x
      (rows.drop rowSplit) (candidates.take candidateSplit) models = true)
    (h11 : checkNormalFormRowsRootCycleOrbitPairBalanced root x
      (rows.drop rowSplit) (candidates.drop candidateSplit) models = true) :
    checkNormalFormRowsRootCycleOrbitPairBalanced root x rows candidates
      models = true := by
  rw [checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff]
  intro y hy z hz
  have hy' : y ∈ rows.take rowSplit ∨ y ∈ rows.drop rowSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hy
  have hz' : z ∈ candidates.take candidateSplit ∨
      z ∈ candidates.drop candidateSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hz
  rcases hy' with hyTake | hyDrop <;>
    rcases hz' with hzTake | hzDrop
  · exact (checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h00 y hyTake z hzTake
  · exact (checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h01 y hyTake z hzDrop
  · exact (checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h10 y hyDrop z hzTake
  · exact (checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
      root x _ _ models).mp h11 y hyDrop z hzDrop

private theorem reverse_mul_cube_eq_one_rootCycle {G : Type*} [Group G]
    (y z : G) (h : (y * z) ^ 3 = 1) : (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

theorem normalFormLogicalOutcome_of_rootCycleUpperBlockGrid {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hclosed : SwapYZClosedModels models)
    (blockCount : ℕ)
    (blocks : Fin blockCount → List (Equiv.Perm (Fin n)))
    (hcover : (List.ofFn blocks).flatten = compatibleInvolutions x)
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormRowsRootCycleOrbitPairBalanced
        root x (blocks i) (blocks j) models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ compatibleInvolutions x)
    (hz : z ∈ compatibleInvolutions x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  rw [← hcover] at hy hz
  rcases List.mem_flatten.mp hy with ⟨rowBlock, hrowBlock, hy⟩
  rcases List.mem_flatten.mp hz with
    ⟨candidateBlock, hcandidateBlock, hz⟩
  rcases List.mem_ofFn.mp hrowBlock with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hcandidateBlock with ⟨j, rfl⟩
  rcases le_total i.val j.val with hij | hji
  · have hout :=
      (checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
        root x (blocks i) (blocks j) models).mp
        (hblocks i j hij) y hy z hz
    simp only [hyz, decide_true, Bool.not_true, Bool.false_or] at hout
    exact normalFormLogicalOutcome_of_checkedOutcomeRootCycle
      root ⟨x, y, z⟩ models hout
  · have hzy : (z * y) ^ 3 = 1 :=
      reverse_mul_cube_eq_one_rootCycle y z hyz
    have hout :=
      (checkNormalFormRowsRootCycleOrbitPairBalanced_eq_true_iff
        root x (blocks j) (blocks i) models).mp
        (hblocks j i hji) z hz y hy
    simp only [hzy, decide_true, Bool.not_true, Bool.false_or] at hout
    apply normalFormLogicalOutcome_of_swapYZ ⟨x, y, z⟩ models hclosed
    simpa only [swapYZ] using
      (normalFormLogicalOutcome_of_checkedOutcomeRootCycle
        root ⟨x, z, y⟩ models hout)

end

end Submission.Section7LowIndexSearch
