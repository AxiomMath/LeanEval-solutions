module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinearMulti

@[expose] public section

/-!
# Sparse finite-matrix certificate evaluation

The selector certificates are sparse.  These lemmas turn the dense finite
sums in `multiCertificateEntry` into sums over the explicitly recorded
nonzero entries, without adding any trusted computation mechanism.
-/

namespace Submission.Section7SelectorCertificates

open scoped BigOperators
open Submission.Section7CocycleLinear
open Submission.Section7CocycleLinearMulti

noncomputable section

def sparseVector {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (entries : List (α × R)) (i : α) : R :=
  (entries.map fun entry ↦ entry.2 * delta entry.1 i).sum

theorem sum_mul_sparseVector {R : Type*} [CommRing R]
    {α : Type*} [Fintype α] [DecidableEq α]
    (entries : List (α × R)) (f : α → R) :
    (∑ i, f i * sparseVector entries i) =
      (entries.map fun entry ↦ f entry.1 * entry.2).sum := by
  induction entries with
  | nil => simp [sparseVector]
  | cons entry entries ih =>
      rcases entry with ⟨index, value⟩
      have hhead :
          (∑ x, f x * (value * delta index x)) = f index * value := by
        simp [delta, mul_assoc, mul_left_comm, mul_comm]
      rw [show sparseVector ((index, value) :: entries) =
          fun x ↦ value * delta index x + sparseVector entries x by rfl]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hhead, ih]
      rfl

theorem sum_sparseVector_mul {R : Type*} [CommRing R]
    {α : Type*} [Fintype α] [DecidableEq α]
    (entries : List (α × R)) (f : α → R) :
    (∑ i, sparseVector entries i * f i) =
      (entries.map fun entry ↦ entry.2 * f entry.1).sum := by
  simpa only [mul_comm] using sum_mul_sparseVector entries f

def multiSparseExtract {R : Type*} [CommRing R]
    {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (left : γ → List (α × R)) (right : γ → List (β × R)) :
    α ⊕ β → γ → R
  | Sum.inl i, j => sparseVector (left j) i
  | Sum.inr i, j => sparseVector (right j) i

def sparseRows {R : Type*} [CommRing R]
    {α β : Type*} [DecidableEq β]
    (rows : α → List (β × R)) : α → β → R :=
  fun i j ↦ sparseVector (rows i) j

def sparseCertificateEntry (p : ℕ) {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (extractLeft : Coordinate n → List (Fin n × ZMod p))
    (extractRight : Coordinate n → List (Fin r × ZMod p))
    (correctRows : Coordinate n → List ((Fin 6 × Fin n) × ZMod p))
    (i j : Coordinate n) : ZMod p :=
  ((extractLeft j).map fun entry ↦
      coboundaryMultiResidualMatrix permutation residual i (Sum.inl entry.1) *
        entry.2).sum +
    ((extractRight j).map fun entry ↦
      coboundaryMultiResidualMatrix permutation residual i (Sum.inr entry.1) *
        entry.2).sum +
    ((correctRows i).map fun entry ↦
      entry.2 * relatorMatrix p permutation entry.1 j).sum

theorem multiCertificateEntry_sparse (p : ℕ) {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (extractLeft : Coordinate n → List (Fin n × ZMod p))
    (extractRight : Coordinate n → List (Fin r × ZMod p))
    (correctRows : Coordinate n → List ((Fin 6 × Fin n) × ZMod p))
    (i j : Coordinate n) :
    multiCertificateEntry p permutation residual
        (multiSparseExtract extractLeft extractRight) (sparseRows correctRows) i j =
      sparseCertificateEntry p permutation residual extractLeft extractRight
        correctRows i j := by
  unfold multiCertificateEntry sparseCertificateEntry
  change
    (∑ k : Fin n,
        coboundaryMultiResidualMatrix permutation residual i (Sum.inl k) *
          sparseVector (extractLeft j) k) +
      (∑ k : Fin r,
        coboundaryMultiResidualMatrix permutation residual i (Sum.inr k) *
          sparseVector (extractRight j) k) +
      (∑ s : Fin 6, ∑ k : Fin n,
        sparseVector (correctRows i) (s, k) *
          relatorMatrix p permutation (s, k) j) = _
  rw [sum_mul_sparseVector, sum_mul_sparseVector]
  have hcorrect :
      (∑ s : Fin 6, ∑ k : Fin n,
        sparseVector (correctRows i) (s, k) *
          relatorMatrix p permutation (s, k) j) =
        ∑ sk : Fin 6 × Fin n,
          sparseVector (correctRows i) sk *
            relatorMatrix p permutation sk j :=
    (Fintype.sum_prod_type (fun sk : Fin 6 × Fin n ↦
      sparseVector (correctRows i) sk *
        relatorMatrix p permutation sk j)).symm
  rw [hcorrect, sum_sparseVector_mul]

inductive SparseTree (α R : Type*) where
  | zero
  | entry (index : α) (value : R)
  | add (left right : SparseTree α R)

def sparseTreeVector {R : Type*} [CommRing R]
    {α : Type*} [DecidableEq α] : SparseTree α R → α → R
  | .zero, _ => 0
  | .entry index value, i => value * delta index i
  | .add left right, i =>
      sparseTreeVector left i + sparseTreeVector right i

def sparseTreeApply {R : Type*} [CommRing R]
    {α : Type*} : SparseTree α R → (α → R) → R
  | .zero, _ => 0
  | .entry index value, f => value * f index
  | .add left right, f => sparseTreeApply left f + sparseTreeApply right f

theorem sum_mul_sparseTreeVector {R : Type*} [CommRing R]
    {α : Type*} [Fintype α] [DecidableEq α]
    (tree : SparseTree α R) (f : α → R) :
    (∑ i, f i * sparseTreeVector tree i) = sparseTreeApply tree f := by
  induction tree with
  | zero => simp [sparseTreeVector, sparseTreeApply]
  | entry index value =>
      simp [sparseTreeVector, sparseTreeApply, delta, mul_assoc,
        mul_left_comm, mul_comm]
  | add left right ihLeft ihRight =>
      simp [sparseTreeVector, sparseTreeApply, mul_add,
        Finset.sum_add_distrib, ihLeft, ihRight]

theorem sum_sparseTreeVector_mul {R : Type*} [CommRing R]
    {α : Type*} [Fintype α] [DecidableEq α]
    (tree : SparseTree α R) (f : α → R) :
    (∑ i, sparseTreeVector tree i * f i) = sparseTreeApply tree f := by
  simpa only [mul_comm] using sum_mul_sparseTreeVector tree f

def multiSparseTreeExtract {R : Type*} [CommRing R]
    {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (left : γ → SparseTree α R) (right : γ → SparseTree β R) :
    α ⊕ β → γ → R
  | Sum.inl i, j => sparseTreeVector (left j) i
  | Sum.inr i, j => sparseTreeVector (right j) i

def sparseTreeRows {R : Type*} [CommRing R]
    {α β : Type*} [DecidableEq β]
    (rows : α → SparseTree β R) : α → β → R :=
  fun i j ↦ sparseTreeVector (rows i) j

def sparseTreeCertificateEntry (p : ℕ) {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (extractLeft : Coordinate n → SparseTree (Fin n) (ZMod p))
    (extractRight : Coordinate n → SparseTree (Fin r) (ZMod p))
    (correctRows : Coordinate n → SparseTree (Fin 6 × Fin n) (ZMod p))
    (i j : Coordinate n) : ZMod p :=
  sparseTreeApply (extractLeft j) (fun k ↦
      coboundaryMultiResidualMatrix permutation residual i (Sum.inl k)) +
    sparseTreeApply (extractRight j) (fun k ↦
      coboundaryMultiResidualMatrix permutation residual i (Sum.inr k)) +
    sparseTreeApply (correctRows i) (fun sk ↦
      relatorMatrix p permutation sk j)

theorem multiCertificateEntry_sparseTree (p : ℕ) {n r : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Fin r → Coordinate n → ZMod p)
    (extractLeft : Coordinate n → SparseTree (Fin n) (ZMod p))
    (extractRight : Coordinate n → SparseTree (Fin r) (ZMod p))
    (correctRows : Coordinate n → SparseTree (Fin 6 × Fin n) (ZMod p))
    (i j : Coordinate n) :
    multiCertificateEntry p permutation residual
        (multiSparseTreeExtract extractLeft extractRight)
        (sparseTreeRows correctRows) i j =
      sparseTreeCertificateEntry p permutation residual extractLeft extractRight
        correctRows i j := by
  unfold multiCertificateEntry sparseTreeCertificateEntry
  change
    (∑ k : Fin n,
        coboundaryMultiResidualMatrix permutation residual i (Sum.inl k) *
          sparseTreeVector (extractLeft j) k) +
      (∑ k : Fin r,
        coboundaryMultiResidualMatrix permutation residual i (Sum.inr k) *
          sparseTreeVector (extractRight j) k) +
      (∑ s : Fin 6, ∑ k : Fin n,
        sparseTreeVector (correctRows i) (s, k) *
          relatorMatrix p permutation (s, k) j) = _
  rw [sum_mul_sparseTreeVector, sum_mul_sparseTreeVector]
  have hcorrect :
      (∑ s : Fin 6, ∑ k : Fin n,
        sparseTreeVector (correctRows i) (s, k) *
          relatorMatrix p permutation (s, k) j) =
        ∑ sk : Fin 6 × Fin n,
          sparseTreeVector (correctRows i) sk *
            relatorMatrix p permutation sk j :=
    (Fintype.sum_prod_type (fun sk : Fin 6 × Fin n ↦
      sparseTreeVector (correctRows i) sk *
        relatorMatrix p permutation sk j)).symm
  rw [hcorrect, sum_sparseTreeVector_mul]

end

end Submission.Section7SelectorCertificates
