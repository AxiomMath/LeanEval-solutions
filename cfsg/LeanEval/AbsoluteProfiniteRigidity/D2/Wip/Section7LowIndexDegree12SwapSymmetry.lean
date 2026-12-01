module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexProductiveFrontierStates

@[expose] public section

/-!
# Swapping the two involution axes in degree twelve

The presentation is symmetric in its two involution generators.  The seven
recorded degree-twelve models are closed under that swap up to a checked
relabelling.  Consequently an upper-triangular frontier-block grid suffices
for logical extraction, even though the executable full checker itself is
not definitionally symmetric.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels
open Submission.Section7PermutationTransitivity

noncomputable section

def swapYZ {n : ℕ} (source : PermTriple n) : PermTriple n :=
  ⟨source.x, source.z, source.y⟩

theorem isProperInvariant_swapYZ_iff {n : ℕ}
    (source : PermTriple n) (S : Finset (Fin n)) :
    IsProperInvariant (swapYZ source) S ↔ IsProperInvariant source S := by
  constructor
  · rintro ⟨hnonempty, hproper, hx, hz, hy⟩
    exact ⟨hnonempty, hproper, hx, hy, hz⟩
  · rintro ⟨hnonempty, hproper, hx, hy, hz⟩
    exact ⟨hnonempty, hproper, hx, hz, hy⟩

theorem isConjugatingRelabelling_swapYZ_iff {n : ℕ}
    (e : Equiv.Perm (Fin n)) (source target : PermTriple n) :
    IsConjugatingRelabelling e (swapYZ source) target ↔
      IsConjugatingRelabelling e source (swapYZ target) := by
  constructor
  · rintro ⟨hx, hz, hy⟩
    exact ⟨hx, hy, hz⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨hx, hz, hy⟩

theorem isConjugatingRelabelling_trans {n : ℕ}
    (e d : Equiv.Perm (Fin n)) (source middle target : PermTriple n)
    (hsource : IsConjugatingRelabelling e source middle)
    (htarget : IsConjugatingRelabelling d middle target) :
    IsConjugatingRelabelling (e.trans d) source target := by
  rcases hsource with ⟨hex, hey, hez⟩
  rcases htarget with ⟨hdx, hdy, hdz⟩
  constructor
  · change d.permCongr (e.permCongr source.x) = target.x
    rw [hex]
    exact hdx
  constructor
  · change d.permCongr (e.permCongr source.y) = target.y
    rw [hey]
    exact hdy
  · change d.permCongr (e.permCongr source.z) = target.z
    rw [hez]
    exact hdz

def SwapYZClosedModels {n : ℕ} (models : List (PermTriple n)) : Prop :=
  ∀ target ∈ models, ∃ target' ∈ models, ∃ e : Equiv.Perm (Fin n),
    IsConjugatingRelabelling e (swapYZ target) target'

/-- The logical content needed from an individual fast outcome.  The
invariant set need not be the particular bounded orbit used by the checker. -/
def NormalFormLogicalOutcome {n : ℕ} (source : PermTriple n)
    (models : List (PermTriple n)) : Prop :=
  (∃ S : Finset (Fin n), IsProperInvariant source S) ∨
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target

theorem normalFormLogicalOutcome_of_checkedOutcomeFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeFast root source models = true) :
    NormalFormLogicalOutcome source models := by
  rcases outcome_of_checkedOutcomeFast root source models h with
    hinvariant | hrecorded
  · exact Or.inl ⟨checkedOrbit root source, hinvariant⟩
  · exact Or.inr hrecorded

theorem normalFormLogicalOutcome_of_swapYZ {n : ℕ}
    (source : PermTriple n) (models : List (PermTriple n))
    (hclosed : SwapYZClosedModels models)
    (h : NormalFormLogicalOutcome (swapYZ source) models) :
    NormalFormLogicalOutcome source models := by
  rcases h with ⟨S, hS⟩ | ⟨target, htarget, e, he⟩
  · exact Or.inl ⟨S, (isProperInvariant_swapYZ_iff source S).mp hS⟩
  · rcases hclosed target htarget with
      ⟨target', htarget', d, hd⟩
    have heswap :
        IsConjugatingRelabelling e source (swapYZ target) :=
      (isConjugatingRelabelling_swapYZ_iff e source target).mp he
    exact Or.inr ⟨target', htarget', e.trans d,
      isConjugatingRelabelling_trans e d source (swapYZ target) target'
        heswap hd⟩

def swapRelabelA : Equiv.Perm (Fin 12) where
  toFun := ![0, 1, 2, 6, 7, 8, 3, 4, 5, 10, 9, 11]
  invFun := ![0, 1, 2, 6, 7, 8, 3, 4, 5, 10, 9, 11]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def swapRelabelB : Equiv.Perm (Fin 12) where
  toFun := ![4, 5, 3, 10, 11, 9, 1, 2, 0, 6, 7, 8]
  invFun := ![8, 6, 7, 2, 0, 1, 9, 10, 11, 5, 3, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def swapRelabelC : Equiv.Perm (Fin 12) := Equiv.refl _

def swapRelabelD : Equiv.Perm (Fin 12) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def swapRelabelE : Equiv.Perm (Fin 12) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def swapRelabelF : Equiv.Perm (Fin 12) where
  toFun := ![5, 3, 4, 6, 7, 8, 10, 11, 9, 0, 1, 2]
  invFun := ![9, 10, 11, 1, 2, 0, 3, 4, 5, 8, 6, 7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def swapRelabelG : Equiv.Perm (Fin 12) where
  toFun := ![6, 7, 8, 11, 9, 10, 0, 1, 2, 4, 5, 3]
  invFun := ![6, 7, 8, 11, 9, 10, 0, 1, 2, 4, 5, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem swapRelabelA_spec :
    IsConjugatingRelabelling swapRelabelA (swapYZ model12A) model12A := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem swapRelabelB_spec :
    IsConjugatingRelabelling swapRelabelB (swapYZ model12B) model12B := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem swapRelabelC_spec :
    IsConjugatingRelabelling swapRelabelC (swapYZ model12C) model12C := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem swapRelabelD_spec :
    IsConjugatingRelabelling swapRelabelD (swapYZ model12D) model12E := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem swapRelabelE_spec :
    IsConjugatingRelabelling swapRelabelE (swapYZ model12E) model12D := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem swapRelabelF_spec :
    IsConjugatingRelabelling swapRelabelF (swapYZ model12F) model12F := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem swapRelabelG_spec :
    IsConjugatingRelabelling swapRelabelG (swapYZ model12G) model12G := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

/-- An explicit certificate that the seven recorded models are closed under
swapping their involution generators. -/
theorem degreeTwelveModels_swapYZClosed :
    SwapYZClosedModels degreeTwelveModels := by
  intro target htarget
  simp [degreeTwelveModels] at htarget
  rcases htarget with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨model12A, by simp [degreeTwelveModels], swapRelabelA,
      swapRelabelA_spec⟩
  · exact ⟨model12B, by simp [degreeTwelveModels], swapRelabelB,
      swapRelabelB_spec⟩
  · exact ⟨model12C, by simp [degreeTwelveModels], swapRelabelC,
      swapRelabelC_spec⟩
  · exact ⟨model12E, by simp [degreeTwelveModels], swapRelabelD,
      swapRelabelD_spec⟩
  · exact ⟨model12D, by simp [degreeTwelveModels], swapRelabelE,
      swapRelabelE_spec⟩
  · exact ⟨model12F, by simp [degreeTwelveModels], swapRelabelF,
      swapRelabelF_spec⟩
  · exact ⟨model12G, by simp [degreeTwelveModels], swapRelabelG,
      swapRelabelG_spec⟩

private theorem reverse_mul_cube_eq_one {G : Type*} [Group G]
    (y z : G) (h : (y * z) ^ 3 = 1) : (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

private theorem checkedOutcomeFast_of_frontierStatePair {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (row candidate : InvolutionFrontierState n)
    (models : List (PermTriple n))
    (hpair : checkNormalFormFrontierStatePairFast root x row candidate
      models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ row.candidates x) (hz : z ∈ candidate.candidates x)
    (hyz : (y * z) ^ 3 = 1) :
    checkedOutcomeFast root ⟨x, y, z⟩ models = true := by
  simp only [checkNormalFormFrontierStatePairFast_eq,
    checkNormalFormRowsFast, checkedAllTail_eq_all,
    List.all_eq_true] at hpair
  have hout := hpair y hy z hz
  simpa only [hyz, decide_true, Bool.not_true,
    Bool.false_or] using hout

/-- Divide-and-conquer checking of the upper triangle of an explicit state
list.  A diagonal state is checked against itself in full. -/
def checkNormalFormFrontierStateUpperTriangleFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n)) :
    List (InvolutionFrontierState n) → Bool
  | [] => true
  | row :: rows =>
      checkedAllBalanced (row :: rows) (fun candidate =>
        checkNormalFormFrontierStatePairFast root x row candidate models) &&
      checkNormalFormFrontierStateUpperTriangleFast root x models rows

theorem checkNormalFormFrontierStateUpperTriangleFast_pair_or_pair {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (states : List (InvolutionFrontierState n)) :
    checkNormalFormFrontierStateUpperTriangleFast root x models states = true →
      ∀ row ∈ states, ∀ candidate ∈ states,
        checkNormalFormFrontierStatePairFast root x row candidate models = true ∨
        checkNormalFormFrontierStatePairFast root x candidate row models = true := by
  induction states with
  | nil => simp
  | cons head states ih =>
      intro hcheck row hrow candidate hcandidate
      rw [checkNormalFormFrontierStateUpperTriangleFast,
        Bool.and_eq_true, checkedAllBalanced_eq_all,
        List.all_eq_true] at hcheck
      simp only [List.mem_cons] at hrow hcandidate
      rcases hrow with rfl | hrow <;>
        rcases hcandidate with rfl | hcandidate
      · exact Or.inl (hcheck.1 _ (by simp))
      · exact Or.inl (hcheck.1 candidate (by simp [hcandidate]))
      · exact Or.inr (hcheck.1 row (by simp [hrow]))
      · exact ih hcheck.2 row hrow candidate hcandidate

private theorem checkedOutcomeFast_of_frontierStateLists {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n))
    (hlists : checkNormalFormFrontierStateListsFast root x rows candidates
      models = true)
    (row candidate : InvolutionFrontierState n)
    (hrow : row ∈ rows) (hcandidate : candidate ∈ candidates)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ row.candidates x) (hz : z ∈ candidate.candidates x)
    (hyz : (y * z) ^ 3 = 1) :
    checkedOutcomeFast root ⟨x, y, z⟩ models = true := by
  have hpair :=
    (checkNormalFormFrontierStateListsFast_eq_true_iff
      root x rows candidates models).mp hlists
      row hrow candidate hcandidate
  exact checkedOutcomeFast_of_frontierStatePair root x row candidate models
    hpair y z hy hz hyz

/-- Logical extraction from an upper-triangular grid of arbitrary state
blocks.  `hcover` is purely structural and contains no outcome computation. -/
theorem normalFormLogicalOutcome_of_frontierStateUpperBlockGrid {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hclosed : SwapYZClosedModels models)
    (states : List (InvolutionFrontierState n))
    (blockCount : ℕ)
    (blocks : Fin blockCount → List (InvolutionFrontierState n))
    (hcover : (List.ofFn blocks).flatten = states)
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormFrontierStateListsFast root x (blocks i) (blocks j)
        models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ states.flatMap (InvolutionFrontierState.candidates x))
    (hz : z ∈ states.flatMap (InvolutionFrontierState.candidates x))
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  rcases List.mem_flatMap.mp hy with ⟨row, hrow, hy⟩
  rcases List.mem_flatMap.mp hz with ⟨candidate, hcandidate, hz⟩
  rw [← hcover] at hrow hcandidate
  rcases List.mem_flatten.mp hrow with ⟨rowBlock, hrowBlock, hrow⟩
  rcases List.mem_flatten.mp hcandidate with
    ⟨candidateBlock, hcandidateBlock, hcandidate⟩
  rcases List.mem_ofFn.mp hrowBlock with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hcandidateBlock with ⟨j, rfl⟩
  rcases le_total i.val j.val with hij | hji
  · have hout := checkedOutcomeFast_of_frontierStateLists root x
      (blocks i) (blocks j) models (hblocks i j hij)
      row candidate hrow hcandidate y z hy hz hyz
    exact normalFormLogicalOutcome_of_checkedOutcomeFast
      root ⟨x, y, z⟩ models hout
  · have hzy : (z * y) ^ 3 = 1 :=
      reverse_mul_cube_eq_one y z hyz
    have hout := checkedOutcomeFast_of_frontierStateLists root x
      (blocks j) (blocks i) models (hblocks j i hji)
      candidate row hcandidate hrow z y hz hy hzy
    apply normalFormLogicalOutcome_of_swapYZ ⟨x, y, z⟩ models hclosed
    simpa only [swapYZ] using
      (normalFormLogicalOutcome_of_checkedOutcomeFast
        root ⟨x, z, y⟩ models hout)

/-- Specialization to productive frontiers.  This is the bridge used by a
generated upper-triangular degree-twelve block certificate. -/
theorem normalFormLogicalOutcome_of_productiveFrontierUpperBlockGrid {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hclosed : SwapYZClosedModels models)
    (depth blockCount : ℕ)
    (blocks : Fin blockCount → List (InvolutionFrontierState n))
    (hcover : (List.ofFn blocks).flatten =
      productiveInvolutionFrontierStates depth x)
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormFrontierStateListsFast root x (blocks i) (blocks j)
        models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ compatibleInvolutions x)
    (hz : z ∈ compatibleInvolutions x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  apply normalFormLogicalOutcome_of_frontierStateUpperBlockGrid
    root x models hclosed (productiveInvolutionFrontierStates depth x)
      blockCount blocks hcover hblocks y z
  · simpa only [productiveInvolutionFrontierStates_flatMap] using hy
  · simpa only [productiveInvolutionFrontierStates_flatMap] using hz
  · exact hyz

theorem recordedRelabelling_of_normalFormLogicalOutcome_of_transitive {n : ℕ}
    (source : PermTriple n) (models : List (PermTriple n))
    (htrans : IsTransitiveTriple source.x source.y source.z)
    (houtcome : NormalFormLogicalOutcome source models) :
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rcases houtcome with ⟨S, hS⟩ | hrecorded
  · exact (not_isTransitiveTriple_of_isProperInvariant source S hS htrans).elim
  · exact hrecorded

end

end Submission.Section7LowIndexSearch
