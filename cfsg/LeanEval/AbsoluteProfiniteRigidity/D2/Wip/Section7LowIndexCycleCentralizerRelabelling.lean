module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexRootCycleInvariant

@[expose] public section

/-!
# Explicit centralizer relabelling candidates

The normalized degree-nine and degree-ten generators consist of three
three-cycles (and, in degree ten, one fixed point).  Their centralizers are
the 162 block permutations and independent rotations of those cycles.  The
functions below enumerate that small family directly, so a conjugacy check
does not repeatedly propagate and look up an orbit-pair table.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels
open Submission.Section7InvolutionMatching

noncomputable section

def finThreeAdd (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

def threeBlockPermutations : List (Fin 3 → Fin 3) :=
  [![0, 1, 2], ![0, 2, 1], ![1, 0, 2],
    ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

def threeBlockPhases : List (Fin 3 → Fin 3) :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 3).map fun c => ![a, b, c]

def finNineBlock (i : Fin 9) : Fin 3 :=
  ⟨i.val / 3, by omega⟩

def finNinePosition (i : Fin 9) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩

def finNineOfBlockPosition (block position : Fin 3) : Fin 9 :=
  ⟨3 * block.val + position.val, by omega⟩

def degreeNineCentralizerFunction
    (blockPermutation phase : Fin 3 → Fin 3) : Fin 9 → Fin 9 :=
  fun i =>
    finNineOfBlockPosition
      (blockPermutation (finNineBlock i))
      (finThreeAdd (finNinePosition i) (phase (finNineBlock i)))

def degreeNineCentralizerFunctions : List (Fin 9 → Fin 9) :=
  threeBlockPermutations.flatMap fun blockPermutation =>
    threeBlockPhases.map fun phase =>
      degreeNineCentralizerFunction blockPermutation phase

/-- The inexpensive generator checks come first.  A surviving candidate is
still subjected to the full injectivity and three-generator checker. -/
def IsConjugatingFunctionScreened {n : ℕ} (f : Fin n → Fin n)
    (source target : PermTriple n) : Prop :=
  (∀ i, f (source.y i) = target.y (f i)) ∧
  (∀ i, f (source.z i) = target.z (f i)) ∧
  IsConjugatingFunctionFast f source target

instance instDecidableIsConjugatingFunctionScreened {n : ℕ}
    (f : Fin n → Fin n) (source target : PermTriple n) :
    Decidable (IsConjugatingFunctionScreened f source target) := by
  unfold IsConjugatingFunctionScreened IsConjugatingFunctionFast
  infer_instance

def hasExplicitFunctionRelabellingFast {n : ℕ}
    (functions : List (Fin n → Fin n))
    (source target : PermTriple n) : Bool :=
  checkedAnyOrbitPairBalanced functions fun f =>
    decide (IsConjugatingFunctionScreened f source target)

theorem exists_conjugatingRelabelling_of_hasExplicitFunctionFast
    {n : ℕ} (functions : List (Fin n → Fin n))
    (source target : PermTriple n)
    (h : hasExplicitFunctionRelabellingFast functions source target = true) :
    ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasExplicitFunctionRelabellingFast,
    checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨f, _, hf⟩
  exact conjugatingRelabelling_of_conjugatingFunctionFast f source target
    (of_decide_eq_true hf).2.2

def hasDegreeNineCentralizerRelabellingFast
    (source target : PermTriple 9) : Bool :=
  checkedAnyOrbitPairBalanced threeBlockPermutations fun blockPermutation =>
    checkedAnyOrbitPairBalanced threeBlockPhases fun phase =>
      decide (IsConjugatingFunctionScreened
        (degreeNineCentralizerFunction blockPermutation phase)
        source target)

theorem exists_conjugatingRelabelling_of_hasDegreeNineCentralizerFast
    (source target : PermTriple 9)
    (h : hasDegreeNineCentralizerRelabellingFast source target = true) :
    ∃ e : Equiv.Perm (Fin 9),
      IsConjugatingRelabelling e source target := by
  rw [hasDegreeNineCentralizerRelabellingFast,
    checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨blockPermutation, _, h⟩
  rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨phase, _, hf⟩
  exact conjugatingRelabelling_of_conjugatingFunctionFast
    (degreeNineCentralizerFunction blockPermutation phase) source target
    (of_decide_eq_true hf).2.2

def checkedOutcomeDegreeNineCentralizer (root : Fin 9)
    (source : PermTriple 9) : Bool :=
  checkedRootShallowOrbitInvariant root source ||
    hasDegreeNineCentralizerRelabellingFast source model9

theorem normalFormLogicalOutcome_of_checkedOutcomeDegreeNineCentralizer
    (root : Fin 9) (source : PermTriple 9)
    (h : checkedOutcomeDegreeNineCentralizer root source = true) :
    NormalFormLogicalOutcome source degreeNineModels := by
  rw [checkedOutcomeDegreeNineCentralizer, Bool.or_eq_true] at h
  rcases h with hinvariant | hrecorded
  · exact Or.inl ⟨(rootShallowOrbitList root source).toFinset,
      isProperInvariant_rootShallowOrbit_of_checked
        root source hinvariant⟩
  · exact Or.inr ⟨model9, by simp [degreeNineModels],
      exists_conjugatingRelabelling_of_hasDegreeNineCentralizerFast
        source model9 hrecorded⟩

def checkNormalFormRowsDegreeNineCentralizer
    (root : Fin 9) (x : Equiv.Perm (Fin 9))
    (rows candidates : List (Equiv.Perm (Fin 9))) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeDegreeNineCentralizer root ⟨x, y, z⟩

theorem checkNormalFormRowsDegreeNineCentralizer_eq_true_iff
    (root : Fin 9) (x : Equiv.Perm (Fin 9))
    (rows candidates : List (Equiv.Perm (Fin 9))) :
    checkNormalFormRowsDegreeNineCentralizer
        root x rows candidates = true ↔
      ∀ y ∈ rows, ∀ z ∈ candidates,
        (!decide ((y * z) ^ 3 = 1) ||
          checkedOutcomeDegreeNineCentralizer root ⟨x, y, z⟩) = true := by
  simp only [checkNormalFormRowsDegreeNineCentralizer,
    checkedAllBalanced_eq_all, List.all_eq_true]

private theorem reverse_mul_cube_eq_one_degreeNineCentralizer
    {G : Type*} [Group G] (y z : G) (h : (y * z) ^ 3 = 1) :
    (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

theorem normalFormLogicalOutcome_of_degreeNineCentralizerUpperBlockGrid
    (root : Fin 9) (x : Equiv.Perm (Fin 9))
    (hclosed : SwapYZClosedModels degreeNineModels)
    (blockCount : ℕ)
    (blocks : Fin blockCount → List (Equiv.Perm (Fin 9)))
    (hcover : (List.ofFn blocks).flatten = compatibleInvolutions x)
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormRowsDegreeNineCentralizer
        root x (blocks i) (blocks j) = true)
    (y z : Equiv.Perm (Fin 9))
    (hy : y ∈ compatibleInvolutions x)
    (hz : z ∈ compatibleInvolutions x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ degreeNineModels := by
  rw [← hcover] at hy hz
  rcases List.mem_flatten.mp hy with ⟨rowBlock, hrowBlock, hy⟩
  rcases List.mem_flatten.mp hz with
    ⟨candidateBlock, hcandidateBlock, hz⟩
  rcases List.mem_ofFn.mp hrowBlock with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hcandidateBlock with ⟨j, rfl⟩
  rcases le_total i.val j.val with hij | hji
  · have hout :=
      (checkNormalFormRowsDegreeNineCentralizer_eq_true_iff
        root x (blocks i) (blocks j)).mp
        (hblocks i j hij) y hy z hz
    simp only [hyz, decide_true, Bool.not_true, Bool.false_or] at hout
    exact normalFormLogicalOutcome_of_checkedOutcomeDegreeNineCentralizer
      root ⟨x, y, z⟩ hout
  · have hzy : (z * y) ^ 3 = 1 :=
      reverse_mul_cube_eq_one_degreeNineCentralizer y z hyz
    have hout :=
      (checkNormalFormRowsDegreeNineCentralizer_eq_true_iff
        root x (blocks j) (blocks i)).mp
        (hblocks j i hji) z hz y hy
    simp only [hzy, decide_true, Bool.not_true, Bool.false_or] at hout
    apply normalFormLogicalOutcome_of_swapYZ
      ⟨x, y, z⟩ degreeNineModels hclosed
    simpa only [swapYZ] using
      (normalFormLogicalOutcome_of_checkedOutcomeDegreeNineCentralizer
        root ⟨x, z, y⟩ hout)

end

end Submission.Section7LowIndexSearch
