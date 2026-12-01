module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7InvolutionMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-!
# Certified low-index search

This file contains the small, proof-producing checker used after the
order-three generator has been normalized.  A relabelling candidate is built
by propagating the image of one point along the three generators.  Candidates
are accepted only after their three conjugacy equations have been checked.
For a nontransitive triple, the finite orbit of `0` supplies a checked proper
invariant set.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels
open Submission.Section7PermutationTransitivity

noncomputable section

/-- State used to propagate a possible equivariant relabelling. -/
structure RelabelState (n : ℕ) where
  seen : Finset (Fin n)
  label : Vector (Fin n) n

def RelabelState.assign {n : ℕ} (s : RelabelState n)
    (i j : Fin n) : RelabelState n :=
  { seen := insert i s.seen
    label := s.label.set i j i.isLt }

/-- One propagation pass through all points.  Newly encountered points may
also be used later in the same pass; repeating `n` times is therefore more
than enough for a transitive degree-`n` triple. -/
def expandRelabelState {n : ℕ} (source target : PermTriple n)
    (s : RelabelState n) : RelabelState n :=
  (List.finRange n).foldl (fun s i =>
    if i ∈ s.seen then
      let j := s.label.get i
      let s := s.assign (source.x i) (target.x j)
      let s := s.assign (source.y i) (target.y j)
      s.assign (source.z i) (target.z j)
    else s) s

def propagateRelabelState {n : ℕ}
    (source target : PermTriple n) :
    ℕ → RelabelState n → RelabelState n
  | 0, s => s
  | fuel + 1, s =>
      if s.seen.card = n then s
      else propagateRelabelState source target fuel
        (expandRelabelState source target s)

/-- The possible relabelling function determined by the prescribed images
of one source point and one target point.  We deliberately retain a plain
function here: its bijectivity and equivariance are checked computationally,
and only the soundness theorem below turns it into an equivalence.  Thus no
noncomputable inverse participates in the finite check. -/
def relabelCandidate {n : ℕ} (source target : PermTriple n)
    (root targetRoot : Fin n) : Fin n → Fin n :=
  let initial : RelabelState n :=
    { seen := {root}
      label := Vector.replicate n targetRoot }
  let final := propagateRelabelState source target n initial
  final.label.get

/-- At most `n` relabellings need be tried: equivariance determines a map
out of a transitive triple once the image of `root` is fixed. -/
def relabelCandidates {n : ℕ} (root : Fin n)
    (source target : PermTriple n) : List (Fin n → Fin n) :=
  (List.finRange n).map fun targetRoot =>
    relabelCandidate source target root targetRoot

def IsConjugatingRelabelling {n : ℕ} (e : Equiv.Perm (Fin n))
    (source target : PermTriple n) : Prop :=
  e.permCongr source.x = target.x ∧
  e.permCongr source.y = target.y ∧
  e.permCongr source.z = target.z

/-- Computable forward-map formulation of a conjugating relabelling. -/
def IsConjugatingFunction {n : ℕ} (f : Fin n → Fin n)
    (source target : PermTriple n) : Prop :=
  Function.Bijective f ∧
  (∀ i, f (source.x i) = target.x (f i)) ∧
  (∀ i, f (source.y i) = target.y (f i)) ∧
  (∀ i, f (source.z i) = target.z (f i))

/-- Executable conjugacy certificate using only injectivity.  Since source
and target have the same finite underlying type, injectivity already gives
bijectivity; avoiding a second surjectivity search materially shortens the
degree-twelve computation. -/
def IsConjugatingFunctionFast {n : ℕ} (f : Fin n → Fin n)
    (source target : PermTriple n) : Prop :=
  (List.map f (List.finRange n)).Nodup ∧
  (∀ i, f (source.x i) = target.x (f i)) ∧
  (∀ i, f (source.y i) = target.y (f i)) ∧
  (∀ i, f (source.z i) = target.z (f i))

/-- The checker must use the finite, computational decision procedures for
bijectivity and bounded universal quantification.  Recording this instance
explicitly prevents elaboration from falling back to classical
decidability inside the executable search. -/
instance instDecidableIsConjugatingFunction {n : ℕ}
    (f : Fin n → Fin n) (source target : PermTriple n) :
    Decidable (IsConjugatingFunction f source target) := by
  unfold IsConjugatingFunction
  infer_instance

instance instDecidableIsConjugatingFunctionFast {n : ℕ}
    (f : Fin n → Fin n) (source target : PermTriple n) :
    Decidable (IsConjugatingFunctionFast f source target) := by
  unfold IsConjugatingFunctionFast
  infer_instance

/-- Boolean search for a relabelling, with every returned candidate checked
against the full triple. -/
def hasRelabelling {n : ℕ} (root : Fin n)
  (source target : PermTriple n) : Bool :=
  (relabelCandidates root source target).any fun f =>
    decide (IsConjugatingFunction f source target)

theorem exists_conjugatingRelabelling_of_hasRelabelling {n : ℕ}
    (root : Fin n) (source target : PermTriple n)
    (h : hasRelabelling root source target = true) :
    ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasRelabelling, List.any_eq_true] at h
  rcases h with ⟨f, _, hf⟩
  rcases of_decide_eq_true hf with ⟨hfbij, hfx, hfy, hfz⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hfbij
  refine ⟨e, ?_⟩
  constructor
  · apply Equiv.ext
    intro i
    change e (source.x (e.symm i)) = target.x i
    calc
      e (source.x (e.symm i)) =
          target.x (e (e.symm i)) := by
        change f (source.x (e.symm i)) = target.x (f (e.symm i))
        exact hfx (e.symm i)
      _ = target.x i := by rw [e.apply_symm_apply]
  constructor
  · apply Equiv.ext
    intro i
    change e (source.y (e.symm i)) = target.y i
    calc
      e (source.y (e.symm i)) =
          target.y (e (e.symm i)) := by
        change f (source.y (e.symm i)) = target.y (f (e.symm i))
        exact hfy (e.symm i)
      _ = target.y i := by rw [e.apply_symm_apply]
  · apply Equiv.ext
    intro i
    change e (source.z (e.symm i)) = target.z i
    calc
      e (source.z (e.symm i)) =
          target.z (e (e.symm i)) := by
        change f (source.z (e.symm i)) = target.z (f (e.symm i))
        exact hfz (e.symm i)
      _ = target.z i := by rw [e.apply_symm_apply]

def hasRelabellingFast {n : ℕ} (root : Fin n)
    (source target : PermTriple n) : Bool :=
  (relabelCandidates root source target).any fun f =>
    decide (IsConjugatingFunctionFast f source target)

theorem exists_conjugatingRelabelling_of_hasRelabellingFast {n : ℕ}
    (root : Fin n) (source target : PermTriple n)
    (h : hasRelabellingFast root source target = true) :
    ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasRelabellingFast, List.any_eq_true] at h
  rcases h with ⟨f, _, hf⟩
  rcases of_decide_eq_true hf with ⟨hfnodup, hfx, hfy, hfz⟩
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
      e (source.x (e.symm i)) =
          target.x (e (e.symm i)) := by
        change f (source.x (e.symm i)) = target.x (f (e.symm i))
        exact hfx (e.symm i)
      _ = target.x i := by rw [e.apply_symm_apply]
  constructor
  · apply Equiv.ext
    intro i
    change e (source.y (e.symm i)) = target.y i
    calc
      e (source.y (e.symm i)) =
          target.y (e (e.symm i)) := by
        change f (source.y (e.symm i)) = target.y (f (e.symm i))
        exact hfy (e.symm i)
      _ = target.y i := by rw [e.apply_symm_apply]
  · apply Equiv.ext
    intro i
    change e (source.z (e.symm i)) = target.z i
    calc
      e (source.z (e.symm i)) =
          target.z (e (e.symm i)) := by
        change f (source.z (e.symm i)) = target.z (f (e.symm i))
        exact hfz (e.symm i)
      _ = target.z i := by rw [e.apply_symm_apply]

/-- One forward-closure pass for an orbit. -/
def expandOrbit {n : ℕ} (source : PermTriple n)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.image source.x ∪ S.image source.y ∪ S.image source.z

def propagateOrbit {n : ℕ} (source : PermTriple n) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | fuel + 1, S =>
      propagateOrbit source fuel (expandOrbit source S)

/-- A concrete finite approximation which has stabilized to the orbit in at
most the degree of the action. -/
def checkedOrbit {n : ℕ} (root : Fin n)
    (source : PermTriple n) : Finset (Fin n) :=
  propagateOrbit source n {root}

private theorem subset_expandOrbit {n : ℕ} (source : PermTriple n)
    (S : Finset (Fin n)) : S ⊆ expandOrbit source S := by
  intro i hi
  simp only [expandOrbit, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl hi))

private theorem subset_propagateOrbit {n : ℕ}
    (source : PermTriple n) (fuel : ℕ) (S : Finset (Fin n)) :
    S ⊆ propagateOrbit source fuel S := by
  induction fuel generalizing S with
  | zero => exact fun _ hi => hi
  | succ fuel ih =>
      rw [propagateOrbit]
      exact (subset_expandOrbit source S).trans
        (ih (expandOrbit source S))

private theorem propagateOrbit_eq_iterate {n : ℕ}
    (source : PermTriple n) (fuel : ℕ) (S : Finset (Fin n)) :
    propagateOrbit source fuel S =
      (expandOrbit source)^[fuel] S := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
      rw [propagateOrbit, ih, Function.iterate_succ_apply]

private theorem iterate_eq_of_fixed {α : Type*} (f : α → α)
    {a : α} (hfixed : f a = a) (k : ℕ) :
    f^[k] a = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hfixed]

private theorem card_add_le_iterate_expandOrbit_of_not_fixed {n : ℕ}
    (source : PermTriple n) (k : ℕ) (S : Finset (Fin n))
    (hfinal :
      expandOrbit source ((expandOrbit source)^[k] S) ≠
        (expandOrbit source)^[k] S) :
    S.card + k ≤ ((expandOrbit source)^[k] S).card := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
      have hfinal' :
          expandOrbit source
              ((expandOrbit source)^[k] (expandOrbit source S)) ≠
            (expandOrbit source)^[k] (expandOrbit source S) := by
        simpa only [Function.iterate_succ_apply] using hfinal
      have hnot : expandOrbit source S ≠ S := by
        intro hfixed
        have hiter :
            (expandOrbit source)^[k] (expandOrbit source S) = S := by
          rw [hfixed]
          exact iterate_eq_of_fixed (expandOrbit source) hfixed k
        apply hfinal'
        rw [hiter, hfixed]
      have hproper : S ⊂ expandOrbit source S := by
        rw [Finset.ssubset_def]
        refine ⟨subset_expandOrbit source S, ?_⟩
        intro hback
        exact hnot (Finset.Subset.antisymm hback
          (subset_expandOrbit source S))
      have hgrow : S.card < (expandOrbit source S).card :=
        Finset.card_lt_card hproper
      have hrest := ih (expandOrbit source S) hfinal'
      rw [Function.iterate_succ_apply]
      omega

private theorem expandOrbit_checkedOrbit_eq {n : ℕ}
    (root : Fin n) (source : PermTriple n) :
    expandOrbit source (checkedOrbit root source) =
      checkedOrbit root source := by
  by_contra hne
  have hfinal :
      expandOrbit source
          ((expandOrbit source)^[n] ({root} : Finset (Fin n))) ≠
        (expandOrbit source)^[n] ({root} : Finset (Fin n)) := by
    simpa only [checkedOrbit, propagateOrbit_eq_iterate] using hne
  have hgrow :=
    card_add_le_iterate_expandOrbit_of_not_fixed source n
      ({root} : Finset (Fin n)) hfinal
  have hle :=
    card_finset_fin_le
      ((expandOrbit source)^[n] ({root} : Finset (Fin n)))
  simp only [Finset.card_singleton] at hgrow
  omega

private theorem perm_mem_iff_of_mapsTo_finset {α : Type*}
    [DecidableEq α] (f : Equiv.Perm α) (S : Finset α)
    (hmap : ∀ i ∈ S, f i ∈ S) (i : α) :
    f i ∈ S ↔ i ∈ S := by
  constructor
  · intro hfi
    have hi := Equiv.Perm.perm_symm_on_of_perm_on_finset
      (f := f) (s := S) hmap hfi
    simpa using hi
  · exact hmap i

/-- The entirely decidable certificate used to reject a nontransitive
candidate. -/
def IsProperInvariant {n : ℕ} (source : PermTriple n)
    (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧
  (∃ i : Fin n, i ∉ S) ∧
  (∀ i, source.x i ∈ S ↔ i ∈ S) ∧
  (∀ i, source.y i ∈ S ↔ i ∈ S) ∧
  (∀ i, source.z i ∈ S ↔ i ∈ S)

/-- Computational decidability for the finite invariant-set certificate. -/
instance instDecidableIsProperInvariant {n : ℕ}
    (source : PermTriple n) (S : Finset (Fin n)) :
    Decidable (IsProperInvariant source S) := by
  unfold IsProperInvariant
  infer_instance

theorem isProperInvariant_checkedOrbit_of_card_lt {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (hcard : (checkedOrbit root source).card < n) :
    IsProperInvariant source (checkedOrbit root source) := by
  let S := checkedOrbit root source
  have hstable : expandOrbit source S = S :=
    expandOrbit_checkedOrbit_eq root source
  have hnonempty : S.Nonempty := by
    refine ⟨root, ?_⟩
    exact subset_propagateOrbit source n ({root} : Finset (Fin n))
      (by simp)
  have hproper : ∃ i : Fin n, i ∉ S := by
    have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
      simpa [S] using hcard
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, hi⟩
  have hxmap : ∀ i ∈ S, source.x i ∈ S := by
    intro i hi
    rw [← hstable]
    simp only [expandOrbit, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
  have hymap : ∀ i ∈ S, source.y i ∈ S := by
    intro i hi
    rw [← hstable]
    simp only [expandOrbit, Finset.mem_union]
    exact Or.inl (Or.inr
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hzmap : ∀ i ∈ S, source.z i ∈ S := by
    intro i hi
    rw [← hstable]
    simp only [expandOrbit, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  exact ⟨hnonempty, hproper,
    fun i => perm_mem_iff_of_mapsTo_finset source.x S hxmap i,
    fun i => perm_mem_iff_of_mapsTo_finset source.y S hymap i,
    fun i => perm_mem_iff_of_mapsTo_finset source.z S hzmap i⟩

theorem not_isTransitiveTriple_of_isProperInvariant {n : ℕ}
    (source : PermTriple n) (S : Finset (Fin n))
    (h : IsProperInvariant source S) :
    ¬ IsTransitiveTriple source.x source.y source.z := by
  rcases h with ⟨⟨i, hi⟩, ⟨j, hj⟩, hx, hy, hz⟩
  apply not_isTransitiveTriple_of_invariant_set
    source.x source.y source.z (S : Set (Fin n))
  · exact ⟨i, hi⟩
  · exact ⟨j, by simpa using hj⟩
  · exact hx
  · exact hy
  · exact hz

/-- Search all recorded targets, short-circuiting as soon as a checked
relabelling is found. -/
def hasRecordedRelabelling {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  models.any fun target => hasRelabelling root source target

def hasRecordedRelabellingFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  models.any fun target => hasRelabellingFast root source target

theorem exists_recorded_conjugatingRelabelling_of_hasRecorded {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : hasRecordedRelabelling root source models = true) :
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasRecordedRelabelling, List.any_eq_true] at h
  rcases h with ⟨target, htarget, htargetcheck⟩
  exact ⟨target, htarget,
    exists_conjugatingRelabelling_of_hasRelabelling
      root source target htargetcheck⟩

theorem exists_recorded_conjugatingRelabelling_of_hasRecordedFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : hasRecordedRelabellingFast root source models = true) :
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e source target := by
  rw [hasRecordedRelabellingFast, List.any_eq_true] at h
  rcases h with ⟨target, htarget, htargetcheck⟩
  exact ⟨target, htarget,
    exists_conjugatingRelabelling_of_hasRelabellingFast
      root source target htargetcheck⟩

/-- The checked outcome for one candidate triple. -/
def checkedOutcome {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  decide (IsProperInvariant source (checkedOrbit root source)) ||
    hasRecordedRelabelling root source models

/-- A computationally cheaper outcome test.  A proper orbit is detected by
its cardinality, so the kernel evaluates the finite orbit only once instead
of replaying it in every invariance conjunct.  Soundness is proved below
from stabilization of the bounded orbit closure. -/
def checkedOutcomeFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  decide ((checkedOrbit root source).card < n) ||
    hasRecordedRelabellingFast root source models

/-- Logical extraction from the cardinality-based outcome checker. -/
theorem outcome_of_checkedOutcomeFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n))
    (h : checkedOutcomeFast root source models = true) :
    IsProperInvariant source (checkedOrbit root source) ∨
      ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
        IsConjugatingRelabelling e source target := by
  rw [checkedOutcomeFast, Bool.or_eq_true] at h
  rcases h with hcard | hrecorded
  · exact Or.inl
      (isProperInvariant_checkedOrbit_of_card_lt root source
        (of_decide_eq_true hcard))
  · exact Or.inr
      (exists_recorded_conjugatingRelabelling_of_hasRecordedFast
        root source models hrecorded)

/-- List-based orbit expansion.  The list is deduplicated after each pass;
for the small degrees used by the certified search this reduces much more
shallowly than repeated finite-set image/union normalization. -/
def expandOrbitList {n : ℕ} (source : PermTriple n)
    (l : List (Fin n)) : List (Fin n) :=
  (l ++ l.map source.x ++ l.map source.y ++ l.map source.z).eraseDups

def propagateOrbitList {n : ℕ} (source : PermTriple n) :
    ℕ → List (Fin n) → List (Fin n)
  | 0, l => l
  | fuel + 1, l =>
      propagateOrbitList source fuel (expandOrbitList source l)

def checkedOrbitList {n : ℕ} (root : Fin n)
    (source : PermTriple n) : List (Fin n) :=
  propagateOrbitList source n [root]

def checkedOutcomeListFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  decide ((checkedOrbitList root source).length < n) ||
    hasRecordedRelabellingFast root source models

private theorem expandOrbitList_toFinset {n : ℕ}
    (source : PermTriple n) (l : List (Fin n)) :
    (expandOrbitList source l).toFinset =
      expandOrbit source l.toFinset := by
  ext i
  simp [expandOrbitList, expandOrbit]

private theorem propagateOrbitList_toFinset {n : ℕ}
    (source : PermTriple n) (fuel : ℕ) (l : List (Fin n)) :
    (propagateOrbitList source fuel l).toFinset =
      propagateOrbit source fuel l.toFinset := by
  induction fuel generalizing l with
  | zero => rfl
  | succ fuel ih =>
      rw [propagateOrbitList, propagateOrbit, ih,
        expandOrbitList_toFinset]

theorem checkedOrbit_card_le_checkedOrbitList_length {n : ℕ}
    (root : Fin n) (source : PermTriple n) :
    (checkedOrbit root source).card ≤
      (checkedOrbitList root source).length := by
  have hset : (checkedOrbitList root source).toFinset =
      checkedOrbit root source := by
    rw [checkedOrbitList, checkedOrbit,
      propagateOrbitList_toFinset]
    simp
  rw [← hset]
  exact List.toFinset_card_le _

theorem outcome_of_checkedOutcomeListFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeListFast root source models = true) :
    IsProperInvariant source (checkedOrbit root source) ∨
      ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
        IsConjugatingRelabelling e source target := by
  rw [checkedOutcomeListFast, Bool.or_eq_true] at h
  rcases h with hcard | hrecorded
  · apply Or.inl
    apply isProperInvariant_checkedOrbit_of_card_lt root source
    exact lt_of_le_of_lt
      (checkedOrbit_card_le_checkedOrbitList_length root source)
      (of_decide_eq_true hcard)
  · exact Or.inr
      (exists_recorded_conjugatingRelabelling_of_hasRecordedFast
        root source models hrecorded)

/-- Kernel evaluation of a long `List.all` can exhaust the recursion-depth
limit even though every individual check is small.  This extensionally
equal checker consumes the list in blocks of sixteen.  Its fuel is only a
structural guard: once the input list is empty the computation stops.  The
fixed budget below covers more blocks than the total number of involutions
in any degree used here; on a longer list the zero-fuel branch is still the
ordinary, extensionally equal `List.all`. -/
def checkedAllAux {α : Type*} (p : α → Bool) :
    ℕ → List α → Bool
  | _, [] => true
  | 0, l => l.all p
  | fuel + 1, l =>
      (l.take 16).all p && checkedAllAux p fuel (l.drop 16)

private theorem checkedAllAux_eq_all {α : Type*} (p : α → Bool)
    (fuel : ℕ) (l : List α) :
    checkedAllAux p fuel l = l.all p := by
  induction fuel generalizing l with
  | zero =>
      cases l <;> rfl
  | succ fuel ih =>
      cases l with
      | nil => rfl
      | cons a l =>
          simp only [checkedAllAux]
          rw [ih, ← List.all_append,
            List.take_append_drop]

def checkedAll {α : Type*} (l : List α)
    (p : α → Bool) : Bool :=
  checkedAllAux p 16384 l

theorem checkedAll_eq_all {α : Type*} (l : List α)
    (p : α → Bool) : checkedAll l p = l.all p :=
  checkedAllAux_eq_all p 16384 l

/-- A tail-recursive formulation of `List.all`.  This is useful when each
individual predicate check is itself deep: unlike a right-associated
Boolean conjunction, already verified prefixes do not remain on the
kernel reduction stack while the next element is checked. -/
def checkedAllTailAux {α : Type*} (p : α → Bool) :
    Bool → List α → Bool
  | acc, [] => acc
  | acc, a :: rest => checkedAllTailAux p (acc && p a) rest

def checkedAllTail {α : Type*} (l : List α)
    (p : α → Bool) : Bool :=
  checkedAllTailAux p true l

private theorem checkedAllTailAux_eq {α : Type*} (p : α → Bool)
    (acc : Bool) (l : List α) :
    checkedAllTailAux p acc l = (acc && l.all p) := by
  induction l generalizing acc with
  | nil => simp [checkedAllTailAux]
  | cons a l ih =>
      rw [checkedAllTailAux, ih]
      simp only [List.all_cons, Bool.and_assoc]

theorem checkedAllTail_eq_all {α : Type*} (l : List α)
    (p : α → Bool) : checkedAllTail l p = l.all p := by
  rw [checkedAllTail, checkedAllTailAux_eq]
  rfl

/-- A divide-and-conquer formulation of `List.all`.  Sixteen bisections are
ample for every finite search frontier in this development; if a longer
list reaches zero fuel, the ordinary checker is used. -/
def checkedAllBalancedAux {α : Type*} (p : α → Bool) :
    ℕ → List α → Bool
  | _, [] => true
  | _, [a] => p a
  | 0, l => l.all p
  | fuel + 1, l =>
      let cut := l.length / 2
      checkedAllBalancedAux p fuel (l.take cut) &&
        checkedAllBalancedAux p fuel (l.drop cut)

private theorem checkedAllBalancedAux_eq_all {α : Type*}
    (p : α → Bool) (fuel : ℕ) (l : List α) :
    checkedAllBalancedAux p fuel l = l.all p := by
  induction fuel generalizing l with
  | zero =>
      cases l with
      | nil => rfl
      | cons a l =>
          cases l with
          | nil => simp [checkedAllBalancedAux]
          | cons b l => simp only [checkedAllBalancedAux]
  | succ fuel ih =>
      cases l with
      | nil => rfl
      | cons a l =>
          cases l with
          | nil => simp [checkedAllBalancedAux]
          | cons b l =>
              simp only [checkedAllBalancedAux]
              rw [ih, ih, ← List.all_append, List.take_append_drop]

def checkedAllBalanced {α : Type*} (l : List α)
    (p : α → Bool) : Bool :=
  checkedAllBalancedAux p 16 l

theorem checkedAllBalanced_eq_all {α : Type*} (l : List α)
    (p : α → Bool) : checkedAllBalanced l p = l.all p :=
  checkedAllBalancedAux_eq_all p 16 l

theorem checkedAllBalanced_eq_checkedAll {α : Type*} (l : List α)
    (p : α → Bool) : checkedAllBalanced l p = checkedAll l p := by
  rw [checkedAllBalanced_eq_all, checkedAll_eq_all]

/-- The immediate recursive branches of the pruned involution search.
Unlike the flattened public list, selecting a late branch does not evaluate
the candidates produced by any earlier branch. -/
def compatibleInvolutionBranchesAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    ℕ → List (Fin n) → Equiv.Perm (Fin n) →
      List (List (Equiv.Perm (Fin n)))
  | 0, _, _ => []
  | fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => [[b]]
        | a :: rest =>
            compatibleInvolutionsAux x fuel rest b ::
              rest.map fun c =>
                compatibleInvolutionsAux x fuel (rest.erase c)
                  (Equiv.swap a c * b)
      else []

private theorem compatibleInvolutionBranchesAux_flatten {n : ℕ}
    (x : Equiv.Perm (Fin n)) (fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    (compatibleInvolutionBranchesAux x fuel remaining b).flatten =
      compatibleInvolutionsAux x fuel remaining b := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      by_cases hpartial : partialCubeCompatibleB x b remaining = true
      · rw [compatibleInvolutionBranchesAux.eq_def,
          compatibleInvolutionsAux.eq_def,
          Nat.add_one]
        simp only
        rw [if_pos hpartial, if_pos hpartial]
        cases remaining with
        | nil => rfl
        | cons a rest =>
            simp only [List.flatten_cons, List.flatMap_def]
      · rw [compatibleInvolutionBranchesAux.eq_def,
          compatibleInvolutionsAux.eq_def,
          Nat.add_one]
        simp only
        rw [if_neg hpartial, if_neg hpartial]
        rfl

/-- Public structural form of the immediate-branch decomposition.  Exposing
this equality lets explicit certificates materialize one shallow subtree at
a time without reducing all of its earlier siblings. -/
theorem compatibleInvolutionBranchesAux_flatten_eq {n : ℕ}
    (x : Equiv.Perm (Fin n)) (fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    (compatibleInvolutionBranchesAux x fuel remaining b).flatten =
      compatibleInvolutionsAux x fuel remaining b :=
  compatibleInvolutionBranchesAux_flatten x fuel remaining b

/-- Root branches of `compatibleInvolutions`.  There are at most `n` of
these in every positive degree: one fixes the first point and each other
branch pairs it with one of the remaining points. -/
def compatibleInvolutionBranches {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    List (List (Equiv.Perm (Fin n))) :=
  compatibleInvolutionBranchesAux x ((List.finRange n).length + 1)
    (List.finRange n) 1

theorem compatibleInvolutionBranches_flatten {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    (compatibleInvolutionBranches x).flatten =
      compatibleInvolutions x := by
  exact compatibleInvolutionBranchesAux_flatten x
    ((List.finRange n).length + 1) (List.finRange n) 1

/-- One root branch, addressed through a list of at most `n` branches rather
than through the potentially much longer flattened candidate list. -/
def compatibleInvolutionBranch {n : ℕ} (x : Equiv.Perm (Fin n))
    (branch : ℕ) : List (Equiv.Perm (Fin n)) :=
  (compatibleInvolutionBranches x).getD branch []

def compatibleInvolutionBranchTail {n : ℕ}
    (x : Equiv.Perm (Fin n)) (branchCount : ℕ) :
    List (Equiv.Perm (Fin n)) :=
  ((compatibleInvolutionBranches x).drop branchCount).flatten

/-- Select a subtree by search decisions before evaluating any sibling.
At a nonterminal node, decision zero is the branch fixing the first
remaining point; decision `i + 1` pairs it with `rest[i]`. -/
def compatibleInvolutionSubtreeAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    List ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) →
      List (Equiv.Perm (Fin n))
  | [], fuel, remaining, b =>
      compatibleInvolutionsAux x fuel remaining b
  | _ :: _, 0, _, _ => []
  | child :: path, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => []
        | a :: rest =>
            match child with
            | 0 => compatibleInvolutionSubtreeAux x path fuel rest b
            | child + 1 =>
                match rest[child]? with
                | none => []
                | some c =>
                    compatibleInvolutionSubtreeAux x path fuel
                      (rest.erase c) (Equiv.swap a c * b)
      else []

def compatibleInvolutionSubtree {n : ℕ}
    (x : Equiv.Perm (Fin n)) (path : List ℕ) :
    List (Equiv.Perm (Fin n)) :=
  compatibleInvolutionSubtreeAux x path
    ((List.finRange n).length + 1) (List.finRange n) 1

/-- Paths to the recursive frontier after at most `depth` decisions.  A
terminal node contributes its current (possibly shorter) path.  These paths
are cheap to retain even when the candidate lists below them are not. -/
def compatibleInvolutionFrontierPathsAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    ℕ → List ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) →
      List (List ℕ)
  | 0, path, _, _, _ => [path]
  | _ + 1, _, 0, _, _ => []
  | depth + 1, path, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => [path]
        | a :: rest =>
            compatibleInvolutionFrontierPathsAux x depth
                (path ++ [0]) fuel rest b ++
              rest.zipIdx.flatMap fun ci =>
                compatibleInvolutionFrontierPathsAux x depth
                  (path ++ [ci.2 + 1]) fuel (rest.erase ci.1)
                  (Equiv.swap a ci.1 * b)
      else []

def compatibleInvolutionFrontierPaths {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) : List (List ℕ) :=
  compatibleInvolutionFrontierPathsAux x depth []
    ((List.finRange n).length + 1) (List.finRange n) 1

/-- The frontier obtained after at most `depth` search decisions.  Terminal
nodes remain singleton chunks; nonterminal nodes are split recursively.
The chunks retain the original left-to-right output order. -/
def compatibleInvolutionChunksAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) →
      List (List (Equiv.Perm (Fin n)))
  | 0, fuel, remaining, b =>
      [compatibleInvolutionsAux x fuel remaining b]
  | _ + 1, 0, _, _ => []
  | depth + 1, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => [[b]]
        | a :: rest =>
            compatibleInvolutionChunksAux x depth fuel rest b ++
              rest.flatMap fun c =>
                compatibleInvolutionChunksAux x depth fuel
                  (rest.erase c) (Equiv.swap a c * b)
      else []

private theorem compatibleInvolutionChunksAux_flatten {n : ℕ}
    (x : Equiv.Perm (Fin n)) (depth fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    (compatibleInvolutionChunksAux x depth fuel remaining b).flatten =
      compatibleInvolutionsAux x fuel remaining b := by
  induction depth generalizing fuel remaining b with
  | zero =>
      rw [compatibleInvolutionChunksAux.eq_def]
      simp only
      exact List.flatten_singleton
  | succ depth ih =>
      cases fuel with
      | zero =>
          rw [compatibleInvolutionChunksAux.eq_def,
            compatibleInvolutionsAux.eq_def]
          simp only
          rfl
      | succ fuel =>
          by_cases hpartial :
              partialCubeCompatibleB x b remaining = true
          · rw [compatibleInvolutionChunksAux.eq_def,
              compatibleInvolutionsAux.eq_def, Nat.add_one]
            simp only
            rw [if_pos hpartial, if_pos hpartial]
            cases remaining with
            | nil => rfl
            | cons a rest =>
                rw [List.flatten_append, ih]
                congr 1
                have hchoices : ∀ choices : List (Fin n),
                    (choices.flatMap fun c =>
                      compatibleInvolutionChunksAux x depth fuel
                        (rest.erase c) (Equiv.swap a c * b)).flatten =
                    choices.flatMap fun c =>
                      compatibleInvolutionsAux x fuel
                        (rest.erase c) (Equiv.swap a c * b) := by
                  intro choices
                  induction choices with
                  | nil => rfl
                  | cons c choices ihchoices =>
                      simp only [List.flatMap_cons,
                        List.flatten_append]
                      rw [ih, ihchoices]
                exact hchoices rest
          · rw [compatibleInvolutionChunksAux.eq_def,
              compatibleInvolutionsAux.eq_def, Nat.add_one]
            simp only
            rw [if_neg hpartial, if_neg hpartial]
            rfl

def compatibleInvolutionChunks {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) :
    List (List (Equiv.Perm (Fin n))) :=
  compatibleInvolutionChunksAux x depth
    ((List.finRange n).length + 1) (List.finRange n) 1

theorem compatibleInvolutionChunks_flatten {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) :
    (compatibleInvolutionChunks depth x).flatten =
      compatibleInvolutions x := by
  exact compatibleInvolutionChunksAux_flatten x depth
    ((List.finRange n).length + 1) (List.finRange n) 1

/-- Accumulator-passing traversal of the pruned involution search.  The
accumulator ensures that completed sibling branches do not remain as a
right-associated conjunction while the next candidate is checked. -/
def checkedCompatibleInvolutionsFoldAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool) :
    Bool → ℕ → List (Fin n) → Equiv.Perm (Fin n) → Bool
  | acc, 0, _, _ => acc
  | acc, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => acc && p b
        | a :: rest =>
            let acc :=
              checkedCompatibleInvolutionsFoldAux x p acc fuel rest b
            rest.foldl (fun acc c =>
              checkedCompatibleInvolutionsFoldAux x p acc fuel
                (rest.erase c) (Equiv.swap a c * b)) acc
      else acc

theorem checkedCompatibleInvolutionsFoldAux_eq {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool)
    (acc : Bool) (fuel : ℕ) (remaining : List (Fin n))
    (b : Equiv.Perm (Fin n)) :
    checkedCompatibleInvolutionsFoldAux x p acc fuel remaining b =
      (acc && (compatibleInvolutionsAux x fuel remaining b).all p) := by
  induction fuel generalizing acc remaining b with
  | zero => simp [checkedCompatibleInvolutionsFoldAux,
      compatibleInvolutionsAux]
  | succ fuel ih =>
      by_cases hpartial : partialCubeCompatibleB x b remaining = true
      · rw [checkedCompatibleInvolutionsFoldAux.eq_def,
          compatibleInvolutionsAux.eq_def, Nat.add_one]
        simp only
        rw [if_pos hpartial, if_pos hpartial]
        cases remaining with
        | nil => simp
        | cons a rest =>
            simp only [List.all_append]
            have hchoices : ∀ (choices : List (Fin n)) (acc' : Bool),
                choices.foldl (fun acc c =>
                  checkedCompatibleInvolutionsFoldAux x p acc fuel
                    (rest.erase c) (Equiv.swap a c * b)) acc' =
                  (acc' &&
                    (choices.flatMap fun c =>
                      compatibleInvolutionsAux x fuel (rest.erase c)
                        (Equiv.swap a c * b)).all p) := by
              intro choices
              induction choices with
              | nil => intro acc'; simp
              | cons c choices ihchoices =>
                  intro acc'
                  rw [List.foldl_cons, ih, ihchoices]
                  simp only [List.flatMap_cons, List.all_append,
                    Bool.and_assoc]
            rw [ih, hchoices]
            simp only [Bool.and_assoc]
      · rw [checkedCompatibleInvolutionsFoldAux.eq_def,
          compatibleInvolutionsAux.eq_def, Nat.add_one]
        simp only
        rw [if_neg hpartial, if_neg hpartial]
        simp

def checkedCompatibleInvolutionsFold {n : ℕ}
    (x : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) → Bool) : Bool :=
  checkedCompatibleInvolutionsFoldAux x p true
    ((List.finRange n).length + 1) (List.finRange n) 1

theorem checkedCompatibleInvolutionsFold_eq_all {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool) :
    checkedCompatibleInvolutionsFold x p =
      (compatibleInvolutions x).all p := by
  rw [checkedCompatibleInvolutionsFold,
    checkedCompatibleInvolutionsFoldAux_eq]
  rfl

/-- Navigate to one recursive subtree before starting the accumulator
traversal.  Late subtrees therefore do not construct or check any earlier
siblings. -/
def checkedCompatibleInvolutionSubtreeFoldAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool) :
    Bool → List ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) → Bool
  | acc, [], fuel, remaining, b =>
      checkedCompatibleInvolutionsFoldAux x p acc fuel remaining b
  | acc, _ :: _, 0, _, _ => acc
  | acc, child :: path, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => acc
        | a :: rest =>
            match child with
            | 0 => checkedCompatibleInvolutionSubtreeFoldAux x p acc
                path fuel rest b
            | child + 1 =>
                match rest[child]? with
                | none => acc
                | some c =>
                    checkedCompatibleInvolutionSubtreeFoldAux x p acc
                      path fuel (rest.erase c) (Equiv.swap a c * b)
      else acc

private theorem checkedCompatibleInvolutionSubtreeFoldAux_eq {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool)
    (acc : Bool) (path : List ℕ) (fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    checkedCompatibleInvolutionSubtreeFoldAux x p acc path fuel remaining b =
      (acc &&
        (compatibleInvolutionSubtreeAux x path fuel remaining b).all p) := by
  induction path generalizing acc fuel remaining b with
  | nil =>
      exact checkedCompatibleInvolutionsFoldAux_eq
        x p acc fuel remaining b
  | cons child path ih =>
      cases fuel with
      | zero =>
          simp [checkedCompatibleInvolutionSubtreeFoldAux,
            compatibleInvolutionSubtreeAux]
      | succ fuel =>
          by_cases hpartial :
              partialCubeCompatibleB x b remaining = true
          · cases remaining with
            | nil =>
                simp [checkedCompatibleInvolutionSubtreeFoldAux,
                  compatibleInvolutionSubtreeAux, hpartial]
            | cons a rest =>
                cases child with
                | zero =>
                    simpa [checkedCompatibleInvolutionSubtreeFoldAux,
                      compatibleInvolutionSubtreeAux, hpartial] using
                      ih acc fuel rest b
                | succ child =>
                    cases hget : rest[child]? with
                    | none =>
                        simp [checkedCompatibleInvolutionSubtreeFoldAux,
                          compatibleInvolutionSubtreeAux, hpartial, hget]
                    | some c =>
                        simpa [checkedCompatibleInvolutionSubtreeFoldAux,
                          compatibleInvolutionSubtreeAux, hpartial, hget] using
                          ih acc fuel (rest.erase c) (Equiv.swap a c * b)
          · simp [checkedCompatibleInvolutionSubtreeFoldAux,
              compatibleInvolutionSubtreeAux, hpartial]

def checkedCompatibleInvolutionSubtreeFold {n : ℕ}
    (x : Equiv.Perm (Fin n)) (path : List ℕ)
    (p : Equiv.Perm (Fin n) → Bool) : Bool :=
  checkedCompatibleInvolutionSubtreeFoldAux x p true path
    ((List.finRange n).length + 1) (List.finRange n) 1

theorem checkedCompatibleInvolutionSubtreeFold_eq_all {n : ℕ}
    (x : Equiv.Perm (Fin n)) (path : List ℕ)
    (p : Equiv.Perm (Fin n) → Bool) :
    checkedCompatibleInvolutionSubtreeFold x path p =
      (compatibleInvolutionSubtree x path).all p := by
  rw [checkedCompatibleInvolutionSubtreeFold,
    checkedCompatibleInvolutionSubtreeFoldAux_eq]
  rfl

/-- Fold a Boolean predicate directly over a depth-indexed search frontier,
without constructing either an intermediate chunk list or its flattening. -/
def checkedCompatibleInvolutionsAtDepthAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool) :
    ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) → Bool
  | 0, fuel, remaining, b =>
      checkedAllBalanced (compatibleInvolutionsAux x fuel remaining b) p
  | _ + 1, 0, _, _ => true
  | depth + 1, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => p b
        | a :: rest =>
            checkedCompatibleInvolutionsAtDepthAux x p depth fuel rest b &&
              checkedAllBalanced rest fun c =>
                checkedCompatibleInvolutionsAtDepthAux x p depth fuel
                  (rest.erase c) (Equiv.swap a c * b)
      else true

private theorem checkedCompatibleInvolutionsAtDepthAux_eq_checkedAll
    {n : ℕ} (x : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) → Bool) (depth fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    checkedCompatibleInvolutionsAtDepthAux x p depth fuel remaining b =
      checkedAll (compatibleInvolutionsAux x fuel remaining b) p := by
  induction depth generalizing fuel remaining b with
  | zero =>
      exact checkedAllBalanced_eq_checkedAll
        (compatibleInvolutionsAux x fuel remaining b) p
  | succ depth ih =>
      cases fuel with
      | zero =>
          rw [checkedCompatibleInvolutionsAtDepthAux.eq_def,
            compatibleInvolutionsAux.eq_def]
          rfl
      | succ fuel =>
          by_cases hpartial :
              partialCubeCompatibleB x b remaining = true
          · rw [checkedCompatibleInvolutionsAtDepthAux.eq_def,
              compatibleInvolutionsAux.eq_def, Nat.add_one]
            simp only
            rw [if_pos hpartial, if_pos hpartial]
            cases remaining with
            | nil =>
                simp only [checkedAll_eq_all, List.all_cons,
                  List.all_nil, Bool.and_true]
            | cons a rest =>
                change (
                  checkedCompatibleInvolutionsAtDepthAux x p depth fuel
                      rest b &&
                    checkedAllBalanced rest (fun c =>
                      checkedCompatibleInvolutionsAtDepthAux x p depth fuel
                        (rest.erase c) (Equiv.swap a c * b))) =
                  checkedAll
                    (compatibleInvolutionsAux x fuel rest b ++
                      rest.flatMap fun c =>
                        compatibleInvolutionsAux x fuel (rest.erase c)
                          (Equiv.swap a c * b)) p
                rw [ih]
                simp only [checkedAllBalanced_eq_all,
                  checkedAll_eq_all, List.all_append, List.all_flatMap]
                apply congrArg (fun q =>
                  (compatibleInvolutionsAux x fuel rest b).all p && q)
                apply congrArg (List.all rest)
                funext c
                rw [ih, checkedAll_eq_all]
          · rw [checkedCompatibleInvolutionsAtDepthAux.eq_def,
              compatibleInvolutionsAux.eq_def, Nat.add_one]
            simp only
            rw [if_neg hpartial, if_neg hpartial]
            rfl

/-- Check every compatible involution by traversing the recursive search
tree directly.  The depth controls only where the traversal switches to
the blockwise list checker; it does not change the checked candidates. -/
def checkedCompatibleInvolutionsAtDepth {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) → Bool) : Bool :=
  checkedCompatibleInvolutionsAtDepthAux x p depth
    ((List.finRange n).length + 1) (List.finRange n) 1

theorem checkedCompatibleInvolutionsAtDepth_eq_checkedAll {n : ℕ}
    (depth : ℕ) (x : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) → Bool) :
    checkedCompatibleInvolutionsAtDepth depth x p =
      checkedAll (compatibleInvolutions x) p := by
  exact checkedCompatibleInvolutionsAtDepthAux_eq_checkedAll x p depth
    ((List.finRange n).length + 1) (List.finRange n) 1

/-- Navigate to one subtree, then use the bounded-depth balanced traversal
inside it. -/
def checkedCompatibleInvolutionSubtreeAtDepthAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool)
    (depth : ℕ) :
    List ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) → Bool
  | [], fuel, remaining, b =>
      checkedCompatibleInvolutionsAtDepthAux x p depth fuel remaining b
  | _ :: _, 0, _, _ => true
  | child :: path, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => true
        | a :: rest =>
            match child with
            | 0 => checkedCompatibleInvolutionSubtreeAtDepthAux x p depth
                path fuel rest b
            | child + 1 =>
                match rest[child]? with
                | none => true
                | some c =>
                    checkedCompatibleInvolutionSubtreeAtDepthAux x p depth
                      path fuel (rest.erase c) (Equiv.swap a c * b)
      else true

private theorem checkedCompatibleInvolutionSubtreeAtDepthAux_eq {n : ℕ}
    (x : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) → Bool)
    (depth : ℕ) (path : List ℕ) (fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    checkedCompatibleInvolutionSubtreeAtDepthAux x p depth path fuel
        remaining b =
      checkedAll (compatibleInvolutionSubtreeAux x path fuel remaining b) p := by
  induction path generalizing fuel remaining b with
  | nil =>
      exact checkedCompatibleInvolutionsAtDepthAux_eq_checkedAll
        x p depth fuel remaining b
  | cons child path ih =>
      cases fuel with
      | zero =>
          simp [checkedCompatibleInvolutionSubtreeAtDepthAux,
            compatibleInvolutionSubtreeAux, checkedAll_eq_all]
      | succ fuel =>
          by_cases hpartial :
              partialCubeCompatibleB x b remaining = true
          · cases remaining with
            | nil =>
                simp [checkedCompatibleInvolutionSubtreeAtDepthAux,
                  compatibleInvolutionSubtreeAux, checkedAll_eq_all,
                  hpartial]
            | cons a rest =>
                cases child with
                | zero =>
                    simpa [checkedCompatibleInvolutionSubtreeAtDepthAux,
                      compatibleInvolutionSubtreeAux, hpartial] using
                      ih fuel rest b
                | succ child =>
                    cases hget : rest[child]? with
                    | none =>
                        simp [checkedCompatibleInvolutionSubtreeAtDepthAux,
                          compatibleInvolutionSubtreeAux, checkedAll_eq_all,
                          hpartial, hget]
                    | some c =>
                        simpa [checkedCompatibleInvolutionSubtreeAtDepthAux,
                          compatibleInvolutionSubtreeAux, hpartial, hget] using
                          ih fuel (rest.erase c) (Equiv.swap a c * b)
          · simp [checkedCompatibleInvolutionSubtreeAtDepthAux,
              compatibleInvolutionSubtreeAux, checkedAll_eq_all, hpartial]

def checkedCompatibleInvolutionSubtreeAtDepth {n : ℕ}
    (x : Equiv.Perm (Fin n)) (path : List ℕ) (depth : ℕ)
    (p : Equiv.Perm (Fin n) → Bool) : Bool :=
  checkedCompatibleInvolutionSubtreeAtDepthAux x p depth path
    ((List.finRange n).length + 1) (List.finRange n) 1

theorem checkedCompatibleInvolutionSubtreeAtDepth_eq_checkedAll {n : ℕ}
    (x : Equiv.Perm (Fin n)) (path : List ℕ) (depth : ℕ)
    (p : Equiv.Perm (Fin n) → Bool) :
    checkedCompatibleInvolutionSubtreeAtDepth x path depth p =
      checkedAll (compatibleInvolutionSubtree x path) p := by
  exact checkedCompatibleInvolutionSubtreeAtDepthAux_eq
    x p depth path ((List.finRange n).length + 1) (List.finRange n) 1

def compatibleInvolutionChunk {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) (chunk : ℕ) :
    List (Equiv.Perm (Fin n)) :=
  (compatibleInvolutionChunks depth x).getD chunk []

def compatibleInvolutionChunkTail {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) (chunkCount : ℕ) :
    List (Equiv.Perm (Fin n)) :=
  ((compatibleInvolutionChunks depth x).drop chunkCount).flatten

/-- Check a specified collection of outer rows against the full collection
of mixed-compatible involutions.  Separating `rows` from `candidates` lets
the concrete certificates be evaluated in independent small commands,
while every row still sees every possible `z`. -/
def checkNormalFormRows {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAll rows fun y =>
    checkedAll (candidates.filter fun z => decide ((y * z) ^ 3 = 1)) fun z =>
      checkedOutcome root ⟨x, y, z⟩ models

/-- Fused candidate traversal for the normal-form checker.  Candidates
that fail the last relator are accepted vacuously, exactly as in the
filtered-list formulation, while compatible candidates are checked
immediately without materializing the candidate list or a chunk grid. -/
def checkNormalFormRowsAgainstCandidateTree {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n)) (candidateDepth : ℕ)
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAll rows fun y =>
    checkedCompatibleInvolutionsAtDepth candidateDepth x fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcome root ⟨x, y, z⟩ models

/-- Tail-recursive evaluation of both axes of the normal-form checker.
The proposition checked is identical to `checkNormalFormRows`; only the
evaluation order differs. -/
def checkNormalFormRowsTail {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedAllTail candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcome root ⟨x, y, z⟩ models

/-- Tail-recursive normal-form evaluation using the cardinality-based orbit
test. -/
def checkNormalFormRowsFast {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedAllTail candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models

/-- Divide-and-conquer evaluation of both axes with the fast orbit
certificate. -/
def checkNormalFormRowsBalancedFast {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models

/-- Fast orbit certificates combined with recursive candidate traversal. -/
def checkNormalFormRowsAgainstCandidateTreeFast {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n)) (candidateDepth : ℕ)
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedCompatibleInvolutionsAtDepth candidateDepth x fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models

/-- Accumulator-passing candidate traversal with the fast orbit
certificate. -/
def checkNormalFormRowsFoldFast {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedCompatibleInvolutionsFold x fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models

/-- Fast checking against one path-addressed candidate subtree. -/
def checkNormalFormRowsAgainstCandidateSubtreeFoldFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n)) (path : List ℕ)
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedCompatibleInvolutionSubtreeFold x path fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models

/-- Fast evaluation on one path-addressed row subtree and one
path-addressed candidate subtree.  Both paths are followed before either
leaf is traversed, so the computation never constructs preceding siblings
on either axis. -/
def checkNormalFormSubtreePairFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowPath candidatePath : List ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkedCompatibleInvolutionSubtreeFold x rowPath fun y =>
    checkedCompatibleInvolutionSubtreeFold x candidatePath fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models

theorem checkNormalFormSubtreePairFast_eq {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowPath candidatePath : List ℕ)
    (models : List (PermTriple n)) :
    checkNormalFormSubtreePairFast root x rowPath candidatePath models =
      checkNormalFormRowsFast root x
        (compatibleInvolutionSubtree x candidatePath)
        (compatibleInvolutionSubtree x rowPath) models := by
  simp only [checkNormalFormSubtreePairFast, checkNormalFormRowsFast,
    checkedCompatibleInvolutionSubtreeFold_eq_all,
    checkedAllTail_eq_all]

/-- Check one row subtree against every path-addressed leaf of a candidate
frontier.  The path list contains only short natural-number lists, and each
candidate subtree is entered before its candidates are generated. -/
def checkNormalFormRowSubtreeAgainstCandidatePathsFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowPath : List ℕ) (candidateDepth : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced (compatibleInvolutionFrontierPaths candidateDepth x)
    fun candidatePath =>
      checkNormalFormSubtreePairFast root x rowPath candidatePath models

/-- A bounded block of candidate-frontier paths.  Array extraction avoids a
linear `drop` reduction when a late block is selected. -/
def normalFormCandidatePathBlock {n : ℕ} (depth blockSize block : ℕ)
    (x : Equiv.Perm (Fin n)) : List (List ℕ) :=
  ((compatibleInvolutionFrontierPaths depth x).toArray.extract
    (block * blockSize) (block * blockSize + blockSize)).toList

def normalFormCandidatePathTail {n : ℕ}
    (depth blockSize blockCount : ℕ) (x : Equiv.Perm (Fin n)) :
    List (List ℕ) :=
  ((compatibleInvolutionFrontierPaths depth x).toArray.extract
    (blockCount * blockSize)).toList

/-- One row subtree against a bounded block of candidate paths. -/
def checkNormalFormRowSubtreeAgainstCandidatePathBlockFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowPath : List ℕ) (candidateDepth blockSize block : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced
    (normalFormCandidatePathBlock candidateDepth blockSize block x)
    fun candidatePath =>
      checkNormalFormSubtreePairFast root x rowPath candidatePath models

/-- Path-addressed accumulator traversal using the list-based orbit
certificate. -/
def checkNormalFormRowsAgainstCandidateSubtreeFoldListFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n)) (path : List ℕ)
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedCompatibleInvolutionSubtreeFold x path fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeListFast root ⟨x, y, z⟩ models

theorem checkNormalFormRowsTail_eq {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsTail root x candidates rows models =
      checkNormalFormRows root x candidates rows models := by
  simp only [checkNormalFormRowsTail, checkNormalFormRows,
    checkedAllTail_eq_all, checkedAll_eq_all]
  apply congrArg (List.all rows)
  funext y
  rw [List.all_filter]

theorem checkNormalFormRowsAgainstCandidateTree_eq {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n)) (candidateDepth : ℕ)
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsAgainstCandidateTree root x candidateDepth rows models =
      checkNormalFormRows root x (compatibleInvolutions x) rows models := by
  simp only [checkNormalFormRowsAgainstCandidateTree,
    checkNormalFormRows, checkedAll_eq_all,
    checkedCompatibleInvolutionsAtDepth_eq_checkedAll]
  apply congrArg (List.all rows)
  funext y
  rw [List.all_filter]

/-- Candidate-side chunking of the normal-form checker.  Both levels use
the shallow `checkedAll` iterator.  In particular, evaluating one row chunk
never constructs the flattened recursive search tree of possible `z`'s. -/
def checkNormalFormRowsAgainstChunks {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidateChunks : List (List (Equiv.Perm (Fin n))))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAll rows fun y =>
    checkedAll candidateChunks fun candidates =>
      checkedAll
        (candidates.filter fun z => decide ((y * z) ^ 3 = 1)) fun z =>
          checkedOutcome root ⟨x, y, z⟩ models

/-- Tail-recursive evaluation of a candidate frontier.  Both the frontier
and each subtree are consumed without retaining checked prefixes on the
reduction stack. -/
def checkNormalFormRowsAgainstChunksTail {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidateChunks : List (List (Equiv.Perm (Fin n))))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail rows fun y =>
    checkedAllTail candidateChunks fun candidates =>
      checkedAllTail candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
          checkedOutcome root ⟨x, y, z⟩ models

/-- Divide-and-conquer evaluation of a candidate frontier with the fast
cardinality/conjugacy outcome certificate. -/
def checkNormalFormRowsAgainstChunksBalancedFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidateChunks : List (List (Equiv.Perm (Fin n))))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidateChunks fun candidates =>
      checkedAllBalanced candidates fun z =>
        !decide ((y * z) ^ 3 = 1) ||
          checkedOutcomeFast root ⟨x, y, z⟩ models

theorem checkNormalFormRowsAgainstChunksTail_flatten {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidateChunks : List (List (Equiv.Perm (Fin n))))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsAgainstChunksTail root x candidateChunks rows models =
      checkNormalFormRows root x candidateChunks.flatten rows models := by
  simp only [checkNormalFormRowsAgainstChunksTail, checkNormalFormRows,
    checkedAllTail_eq_all, checkedAll_eq_all]
  apply congrArg (List.all rows)
  funext y
  rw [List.all_filter, List.all_flatten]

theorem checkNormalFormRowsAgainstChunks_flatten {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidateChunks : List (List (Equiv.Perm (Fin n))))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsAgainstChunks root x candidateChunks rows models =
      checkNormalFormRows root x candidateChunks.flatten rows models := by
  simp only [checkNormalFormRowsAgainstChunks, checkNormalFormRows,
    checkedAll_eq_all]
  apply congrArg (List.all rows)
  funext y
  rw [List.filter_flatten, List.all_flatten, List.all_map]
  rfl

theorem checkNormalFormRowsAgainstChunksBalancedFast_flatten {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidateChunks : List (List (Equiv.Perm (Fin n))))
    (rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsAgainstChunksBalancedFast root x candidateChunks
        rows models =
      checkNormalFormRowsFast root x candidateChunks.flatten rows models := by
  simp only [checkNormalFormRowsAgainstChunksBalancedFast,
    checkNormalFormRowsFast, checkedAllBalanced_eq_all,
    checkedAllTail_eq_all, List.all_flatten]

private theorem checkNormalFormRows_append {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidates left right : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRows root x candidates (left ++ right) models =
      (checkNormalFormRows root x candidates left models &&
        checkNormalFormRows root x candidates right models) := by
  simp only [checkNormalFormRows, checkedAll_eq_all, List.all_append]

private theorem checkNormalFormRowsFast_append {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (candidates left right : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsFast root x candidates (left ++ right) models =
      (checkNormalFormRowsFast root x candidates left models &&
        checkNormalFormRowsFast root x candidates right models) := by
  simp only [checkNormalFormRowsFast, checkedAllTail_eq_all,
    List.all_append]

private theorem checkNormalFormRows_eq_true_of_take_drop {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) (cut : ℕ)
    (htake : checkNormalFormRows root x candidates (rows.take cut)
      models = true)
    (hdrop : checkNormalFormRows root x candidates (rows.drop cut)
      models = true) :
    checkNormalFormRows root x candidates rows models = true := by
  rw [← List.take_append_drop cut rows, checkNormalFormRows_append,
    htake, hdrop, Bool.true_and]

private theorem checkNormalFormRows_eq_true_of_branches {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidates : List (Equiv.Perm (Fin n)))
    (branches : List (List (Equiv.Perm (Fin n))))
    (models : List (PermTriple n)) (branchCount : ℕ)
    (hbranches : ∀ i, i < branchCount →
      checkNormalFormRows root x candidates (branches.getD i [])
        models = true)
    (htail : checkNormalFormRows root x candidates
      (branches.drop branchCount).flatten models = true) :
    checkNormalFormRows root x candidates branches.flatten models = true := by
  induction branchCount generalizing branches with
  | zero =>
      simpa only [List.drop_zero] using htail
  | succ branchCount ih =>
      cases branches with
      | nil => rfl
      | cons branch branches =>
          rw [List.flatten_cons, checkNormalFormRows_append,
            Bool.and_eq_true]
          constructor
          · simpa only [List.getD, List.getElem?_cons_zero,
              Option.getD_some] using
              hbranches 0 (Nat.zero_lt_succ branchCount)
          · apply ih
            · intro i hi
              simpa only [List.getD, List.getElem?_cons_succ] using
                hbranches i.succ (Nat.succ_lt_succ hi)
            · simpa only [List.drop] using htail

private theorem checkNormalFormRowsFast_eq_true_of_branches {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidates : List (Equiv.Perm (Fin n)))
    (branches : List (List (Equiv.Perm (Fin n))))
    (models : List (PermTriple n)) (branchCount : ℕ)
    (hbranches : ∀ i, i < branchCount →
      checkNormalFormRowsFast root x candidates (branches.getD i [])
        models = true)
    (htail : checkNormalFormRowsFast root x candidates
      (branches.drop branchCount).flatten models = true) :
    checkNormalFormRowsFast root x candidates branches.flatten
      models = true := by
  induction branchCount generalizing branches with
  | zero =>
      simpa only [List.drop_zero] using htail
  | succ branchCount ih =>
      cases branches with
      | nil => rfl
      | cons branch branches =>
          rw [List.flatten_cons, checkNormalFormRowsFast_append,
            Bool.and_eq_true]
          constructor
          · simpa only [List.getD, List.getElem?_cons_zero,
              Option.getD_some] using
              hbranches 0 (Nat.zero_lt_succ branchCount)
          · apply ih
            · intro i hi
              simpa only [List.getD, List.getElem?_cons_succ] using
                hbranches i.succ (Nat.succ_lt_succ hi)
            · simpa only [List.drop] using htail

/-- Reassemble independently evaluated equal-sized row blocks.  The final
tail need not be empty, so this lemma is also usable without first computing
the exact length of the candidate list. -/
def normalFormRowBlock {α : Type*} (blockSize block : ℕ)
    (rows : List α) : List α :=
  (rows.toArray.extract (block * blockSize)
    (block * blockSize + blockSize)).toList

def normalFormRowTail {α : Type*} (blockSize blockCount : ℕ)
    (rows : List α) : List α :=
  (rows.toArray.extract (blockCount * blockSize)).toList

private theorem normalFormRowBlock_eq_drop_take {α : Type*}
    (blockSize block : ℕ) (rows : List α) :
    normalFormRowBlock blockSize block rows =
      (rows.drop (block * blockSize)).take blockSize := by
  simp only [normalFormRowBlock, Array.toList_extract,
    List.toList_toArray, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

private theorem normalFormRowTail_eq_drop {α : Type*}
    (blockSize blockCount : ℕ) (rows : List α) :
    normalFormRowTail blockSize blockCount rows =
      rows.drop (blockCount * blockSize) := by
  rw [normalFormRowTail, ← List.toArray_drop]

private theorem checkNormalFormRows_eq_true_of_blocks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (candidates rows : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) (blockSize blockCount : ℕ)
    (hblocks : ∀ i, i < blockCount →
      checkNormalFormRows root x candidates
        (normalFormRowBlock blockSize i rows) models = true)
    (htail : checkNormalFormRows root x candidates
      (normalFormRowTail blockSize blockCount rows) models = true) :
    checkNormalFormRows root x candidates rows models = true := by
  induction blockCount generalizing rows with
  | zero =>
      simpa only [normalFormRowTail_eq_drop, Nat.zero_mul,
        List.drop_zero] using htail
  | succ blockCount ih =>
      apply checkNormalFormRows_eq_true_of_take_drop
        root x candidates rows models blockSize
      · simpa only [normalFormRowBlock_eq_drop_take, Nat.zero_mul,
          List.drop_zero] using
          hblocks 0 (Nat.zero_lt_succ blockCount)
      · apply ih
        · intro i hi
          simpa only [normalFormRowBlock_eq_drop_take, List.drop_drop,
            Nat.succ_mul, Nat.add_comm] using
            hblocks i.succ (Nat.succ_lt_succ hi)
        · simpa only [normalFormRowTail_eq_drop, List.drop_drop,
            Nat.succ_mul, Nat.add_comm] using htail

/-- Check the last relator only after each of the two mixed-compatible
involutions has been generated.  Keeping the candidates in rows avoids a
large flattened list and makes kernel evaluation shallow. -/
def checkNormalForm {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n)) (models : List (PermTriple n)) : Bool :=
  let candidates := compatibleInvolutions x
  checkNormalFormRows root x candidates candidates models

/-- Cardinality-based normal-form checker used for the largest finite
searches.  Its logical content is extracted independently below. -/
def checkNormalFormFast {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n)) (models : List (PermTriple n)) : Bool :=
  let candidates := compatibleInvolutions x
  checkNormalFormRowsFast root x candidates candidates models

private theorem checkNormalForm_eq_true_of_rows {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hrows : checkNormalFormRows root x (compatibleInvolutions x)
      (compatibleInvolutions x) models = true) :
    checkNormalForm root x models = true := by
  simpa only [checkNormalForm] using hrows

/-- Reassemble the search from its shallow root branches.  Each branch can
be evaluated in a separate module; the final tail accommodates both an
upper bound on the branch count and the degree-zero edge case. -/
theorem checkNormalForm_eq_true_of_branches {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n)) (branchCount : ℕ)
    (hbranches : ∀ i, i < branchCount →
      checkNormalFormRows root x (compatibleInvolutions x)
        (compatibleInvolutionBranch x i) models = true)
    (htail : checkNormalFormRows root x (compatibleInvolutions x)
      (compatibleInvolutionBranchTail x branchCount) models = true) :
    checkNormalForm root x models = true := by
  apply checkNormalForm_eq_true_of_rows
  calc
    checkNormalFormRows root x (compatibleInvolutions x)
        (compatibleInvolutions x) models =
      checkNormalFormRows root x (compatibleInvolutions x)
        (compatibleInvolutionBranches x).flatten models := by
          rw [compatibleInvolutionBranches_flatten]
    _ = true := by
      apply checkNormalFormRows_eq_true_of_branches root x
        (compatibleInvolutions x) (compatibleInvolutionBranches x)
        models branchCount
      · simpa only [compatibleInvolutionBranch] using hbranches
      · simpa only [compatibleInvolutionBranchTail] using htail

/-- Reassemble any depth-indexed search frontier.  Unlike flat row blocks,
late chunks are reached by making search decisions first, so their
evaluation never traverses the candidates produced by earlier siblings. -/
theorem checkNormalForm_eq_true_of_chunks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n)) (depth chunkCount : ℕ)
    (hchunks : ∀ i, i < chunkCount →
      checkNormalFormRows root x (compatibleInvolutions x)
        (compatibleInvolutionChunk depth x i) models = true)
    (htail : checkNormalFormRows root x (compatibleInvolutions x)
      (compatibleInvolutionChunkTail depth x chunkCount) models = true) :
    checkNormalForm root x models = true := by
  apply checkNormalForm_eq_true_of_rows
  calc
    checkNormalFormRows root x (compatibleInvolutions x)
        (compatibleInvolutions x) models =
      checkNormalFormRows root x (compatibleInvolutions x)
        (compatibleInvolutionChunks depth x).flatten models := by
          rw [compatibleInvolutionChunks_flatten]
    _ = true := by
      apply checkNormalFormRows_eq_true_of_branches root x
        (compatibleInvolutions x) (compatibleInvolutionChunks depth x)
        models chunkCount
      · simpa only [compatibleInvolutionChunk] using hchunks
      · simpa only [compatibleInvolutionChunkTail] using htail

/-- Reassemble row chunks whose candidate checks were themselves evaluated
over a recursive candidate frontier.  This is the fully two-dimensional
version used in degree twelve, where flattening either axis exceeds the
kernel recursion limit. -/
theorem checkNormalForm_eq_true_of_chunk_grid {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (rowDepth candidateDepth chunkCount : ℕ)
    (hchunks : ∀ i, i < chunkCount →
      checkNormalFormRowsAgainstChunks root x
        (compatibleInvolutionChunks candidateDepth x)
        (compatibleInvolutionChunk rowDepth x i) models = true)
    (htail : checkNormalFormRowsAgainstChunks root x
      (compatibleInvolutionChunks candidateDepth x)
      (compatibleInvolutionChunkTail rowDepth x chunkCount) models = true) :
    checkNormalForm root x models = true := by
  apply checkNormalForm_eq_true_of_chunks root x models rowDepth chunkCount
  · intro i hi
    have h := hchunks i hi
    rw [checkNormalFormRowsAgainstChunks_flatten,
      compatibleInvolutionChunks_flatten] at h
    exact h
  · have h := htail
    rw [checkNormalFormRowsAgainstChunks_flatten,
      compatibleInvolutionChunks_flatten] at h
    exact h

/-- Reassemble row chunks whose candidate axis is traversed directly in
the recursive search tree.  This avoids materializing either axis in
degree twelve. -/
theorem checkNormalForm_eq_true_of_candidateTree_chunks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (rowDepth candidateDepth chunkCount : ℕ)
    (hchunks : ∀ i, i < chunkCount →
      checkNormalFormRowsAgainstCandidateTree root x candidateDepth
        (compatibleInvolutionChunk rowDepth x i) models = true)
    (htail : checkNormalFormRowsAgainstCandidateTree root x candidateDepth
      (compatibleInvolutionChunkTail rowDepth x chunkCount) models = true) :
    checkNormalForm root x models = true := by
  apply checkNormalForm_eq_true_of_chunks root x models rowDepth chunkCount
  · intro i hi
    rw [← checkNormalFormRowsAgainstCandidateTree_eq root x candidateDepth]
    exact hchunks i hi
  · rw [← checkNormalFormRowsAgainstCandidateTree_eq root x candidateDepth]
    exact htail

/-- Reassemble a fast degree search whose row axis is split into recursive
chunks and whose complete candidate frontier is evaluated by balanced
divide-and-conquer traversal. -/
theorem checkNormalFormFast_eq_true_of_chunk_grid {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (rowDepth candidateDepth chunkCount : ℕ)
    (hchunks : ∀ i, i < chunkCount →
      checkNormalFormRowsAgainstChunksBalancedFast root x
        (compatibleInvolutionChunks candidateDepth x)
        (compatibleInvolutionChunk rowDepth x i) models = true)
    (htail : checkNormalFormRowsAgainstChunksBalancedFast root x
      (compatibleInvolutionChunks candidateDepth x)
      (compatibleInvolutionChunkTail rowDepth x chunkCount)
      models = true) :
    checkNormalFormFast root x models = true := by
  change checkNormalFormRowsFast root x (compatibleInvolutions x)
    (compatibleInvolutions x) models = true
  calc
    checkNormalFormRowsFast root x (compatibleInvolutions x)
        (compatibleInvolutions x) models =
      checkNormalFormRowsFast root x (compatibleInvolutions x)
        (compatibleInvolutionChunks rowDepth x).flatten models := by
          rw [compatibleInvolutionChunks_flatten]
    _ = true := by
      apply checkNormalFormRowsFast_eq_true_of_branches root x
        (compatibleInvolutions x) (compatibleInvolutionChunks rowDepth x)
        models chunkCount
      · intro i hi
        have h := hchunks i hi
        rw [checkNormalFormRowsAgainstChunksBalancedFast_flatten,
          compatibleInvolutionChunks_flatten] at h
        simpa only [compatibleInvolutionChunk] using h
      · have h := htail
        rw [checkNormalFormRowsAgainstChunksBalancedFast_flatten,
          compatibleInvolutionChunks_flatten] at h
        simpa only [compatibleInvolutionChunkTail] using h

theorem checkNormalForm_eq_true_of_blocks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n)) (blockSize blockCount : ℕ)
    (hblocks : ∀ i, i < blockCount →
      checkNormalFormRows root x (compatibleInvolutions x)
        (normalFormRowBlock blockSize i (compatibleInvolutions x))
        models = true)
    (htail : checkNormalFormRows root x (compatibleInvolutions x)
      (normalFormRowTail blockSize blockCount (compatibleInvolutions x))
      models = true) :
    checkNormalForm root x models = true := by
  apply checkNormalForm_eq_true_of_rows
  exact checkNormalFormRows_eq_true_of_blocks root x
    (compatibleInvolutions x) (compatibleInvolutions x) models
    blockSize blockCount hblocks htail

def checkNormalForms {n : ℕ} (root : Fin n)
    (normals : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAll normals fun x => checkNormalForm root x models

def checkNormalFormsFast {n : ℕ} (root : Fin n)
    (normals : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllTail normals fun x => checkNormalFormFast root x models

/-- Logical extraction from the executable checker. -/
theorem classified_of_checkNormalForms {n : ℕ} (root : Fin n)
    (normals : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n))
    (hcheck : checkNormalForms root normals models = true)
    (x y z : Equiv.Perm (Fin n))
    (hx : x ∈ normals)
    (hyinv : y ^ 2 = 1) (hyx : (y * x⁻¹) ^ 3 = 1)
    (hzinv : z ^ 2 = 1) (hzx : (z * x⁻¹) ^ 3 = 1)
    (hyz : (y * z) ^ 3 = 1) :
    IsProperInvariant ⟨x, y, z⟩ (checkedOrbit root ⟨x, y, z⟩) ∨
      ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
        IsConjugatingRelabelling e ⟨x, y, z⟩ target := by
  have hcheck' :
      normals.all (fun x => checkNormalForm root x models) = true := by
    simpa only [checkNormalForms, checkedAll_eq_all] using hcheck
  have hxcheck : checkNormalForm root x models = true :=
    (List.all_eq_true.mp hcheck') x hx
  have hxcheck' :
      (compatibleInvolutions x).all (fun y =>
        ((compatibleInvolutions x).filter
            (fun z => decide ((y * z) ^ 3 = 1))).all fun z =>
          checkedOutcome root ⟨x, y, z⟩ models) = true := by
    simpa only [checkNormalForm, checkNormalFormRows,
      checkedAll_eq_all] using hxcheck
  have hymem : y ∈ compatibleInvolutions x :=
    mem_compatibleInvolutions x y hyinv hyx
  have hzmem : z ∈ compatibleInvolutions x :=
    mem_compatibleInvolutions x z hzinv hzx
  have hzfiltered : z ∈
      (compatibleInvolutions x).filter
        (fun z => decide ((y * z) ^ 3 = 1)) := by
    simp [hzmem, hyz]
  have hycheck := (List.all_eq_true.mp hxcheck') y hymem
  have hout : checkedOutcome root ⟨x, y, z⟩ models = true :=
    (List.all_eq_true.mp hycheck) z hzfiltered
  rw [checkedOutcome, Bool.or_eq_true] at hout
  rcases hout with hinvariant | hrecorded
  · exact Or.inl (of_decide_eq_true hinvariant)
  · exact Or.inr
      (exists_recorded_conjugatingRelabelling_of_hasRecorded
        root ⟨x, y, z⟩ models hrecorded)

/-- Logical extraction from the cardinality-based normal-form checker. -/
theorem classified_of_checkNormalFormsFast {n : ℕ} (root : Fin n)
    (normals : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n))
    (hcheck : checkNormalFormsFast root normals models = true)
    (x y z : Equiv.Perm (Fin n))
    (hx : x ∈ normals)
    (hyinv : y ^ 2 = 1) (hyx : (y * x⁻¹) ^ 3 = 1)
    (hzinv : z ^ 2 = 1) (hzx : (z * x⁻¹) ^ 3 = 1)
    (hyz : (y * z) ^ 3 = 1) :
    IsProperInvariant ⟨x, y, z⟩ (checkedOrbit root ⟨x, y, z⟩) ∨
      ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
        IsConjugatingRelabelling e ⟨x, y, z⟩ target := by
  have hcheck' :
      normals.all (fun x => checkNormalFormFast root x models) = true := by
    simpa only [checkNormalFormsFast, checkedAllTail_eq_all] using hcheck
  have hxcheck : checkNormalFormFast root x models = true :=
    (List.all_eq_true.mp hcheck') x hx
  have hxcheck' :
      (compatibleInvolutions x).all (fun y =>
        (compatibleInvolutions x).all fun z =>
          !decide ((y * z) ^ 3 = 1) ||
            checkedOutcomeFast root ⟨x, y, z⟩ models) = true := by
    simpa only [checkNormalFormFast, checkNormalFormRowsFast,
      checkedAllTail_eq_all] using hxcheck
  have hymem : y ∈ compatibleInvolutions x :=
    mem_compatibleInvolutions x y hyinv hyx
  have hzmem : z ∈ compatibleInvolutions x :=
    mem_compatibleInvolutions x z hzinv hzx
  have hycheck := (List.all_eq_true.mp hxcheck') y hymem
  have hzcheck := (List.all_eq_true.mp hycheck) z hzmem
  have hout : checkedOutcomeFast root ⟨x, y, z⟩ models = true := by
    simpa only [hyz, decide_true, Bool.not_true, Bool.false_or] using hzcheck
  exact outcome_of_checkedOutcomeFast root ⟨x, y, z⟩ models hout

def cycleThree {n : ℕ} (a b c : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c

def normalSixOne : Equiv.Perm (Fin 6) := cycleThree 0 1 2

def degreeSixNormals : List (Equiv.Perm (Fin 6)) :=
  [1, normalSixOne, model6A.x]

def normalSevenOne : Equiv.Perm (Fin 7) := cycleThree 0 1 2

def degreeSevenNormals : List (Equiv.Perm (Fin 7)) :=
  [1, normalSevenOne, model7A.x]

def normalEightOne : Equiv.Perm (Fin 8) := cycleThree 0 1 2

def degreeEightNormals : List (Equiv.Perm (Fin 8)) :=
  [1, normalEightOne, model8A.x]

def normalNineOne : Equiv.Perm (Fin 9) := cycleThree 0 1 2

def normalNineTwo : Equiv.Perm (Fin 9) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def degreeNineNormals : List (Equiv.Perm (Fin 9)) :=
  [1, normalNineOne, normalNineTwo, model9.x]

def normalTenOne : Equiv.Perm (Fin 10) := cycleThree 0 1 2

def normalTenTwo : Equiv.Perm (Fin 10) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def degreeTenNormals : List (Equiv.Perm (Fin 10)) :=
  [1, normalTenOne, normalTenTwo, model10.x]

def normalElevenOne : Equiv.Perm (Fin 11) := cycleThree 0 1 2

def normalElevenTwo : Equiv.Perm (Fin 11) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def normalElevenThree : Equiv.Perm (Fin 11) :=
  cycleThree 0 1 2 * cycleThree 3 4 5 * cycleThree 6 7 8

def degreeElevenNormals : List (Equiv.Perm (Fin 11)) :=
  [1, normalElevenOne, normalElevenTwo, normalElevenThree]

def normalTwelveOne : Equiv.Perm (Fin 12) := cycleThree 0 1 2

def normalTwelveTwo : Equiv.Perm (Fin 12) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def degreeTwelveNormals : List (Equiv.Perm (Fin 12)) :=
  [1, normalTwelveOne, normalTwelveTwo, model12A.x, model12B.x]

def degreeSixModels : List (PermTriple 6) := [model6A, model6B]

def degreeSevenModels : List (PermTriple 7) :=
  [model7A, model7B, model7C, model7D]

def degreeEightModels : List (PermTriple 8) := [model8A, model8B]

def degreeNineModels : List (PermTriple 9) := [model9]

def degreeTenModels : List (PermTriple 10) := [model10]

def degreeElevenModels : List (PermTriple 11) := []

def degreeTwelveModels : List (PermTriple 12) :=
  [model12A, model12B, model12C, model12D, model12E, model12F, model12G]

end

end Submission.Section7LowIndexSearch
