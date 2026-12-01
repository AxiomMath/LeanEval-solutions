module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.F4Poly
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.List.GetD

/-!
# Packed matrices over `GF4` and a verified packed product

A matrix row is a pair of bitmasks `(lo, hi)`; the entry in column `j` is `cf lo hi j`.  The product
of two matrices is computed by `xor`-accumulating scalar multiples of rows, entirely on naturals;
`bitMatP_pmulP` proves it agrees with `Matrix.mul`.
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4 CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Matrix from packed rows. -/
@[expose] def bitMatP (n : ℕ) (rows : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) GF4 :=
  Matrix.of fun i j => cf (rows.getD i (0, 0)).1 (rows.getD i (0, 0)).2 j

/-- Row times matrix, accumulating `xor`s of scalar multiples of the rows of `B`. -/
@[expose] def rowmulP (n : ℕ) (a : ℕ × ℕ) (B : List (ℕ × ℕ)) : ℕ × ℕ :=
  (List.range n).foldl (fun acc k =>
    ((acc.1 ^^^ (smul4 (cf a.1 a.2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).1),
     (acc.2 ^^^ (smul4 (cf a.1 a.2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).2))) (0, 0)

/-- Packed matrix product. -/
@[expose] def pmulP (n : ℕ) (A B : List (ℕ × ℕ)) : List (ℕ × ℕ) := A.map fun a => rowmulP n a B

lemma cf_zero_zero (j : ℕ) : cf 0 0 j = 0 := by simp [cf]

lemma cf_rowmulP_aux (n : ℕ) (a : ℕ × ℕ) (B : List (ℕ × ℕ)) (j : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ × ℕ),
      cf (l.foldl (fun acc k =>
        ((acc.1 ^^^ (smul4 (cf a.1 a.2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).1),
         (acc.2 ^^^ (smul4 (cf a.1 a.2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).2))) acc).1
         (l.foldl (fun acc k =>
        ((acc.1 ^^^ (smul4 (cf a.1 a.2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).1),
         (acc.2 ^^^ (smul4 (cf a.1 a.2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).2))) acc).2 j
        = cf acc.1 acc.2 j + (l.map fun k => cf a.1 a.2 k * cf (B.getD k (0, 0)).1 (B.getD k (0, 0)).2 j).sum
  | [], acc => by simp
  | k :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [cf_rowmulP_aux n a B j l, cf_xor, cf_smul4]
    ring

lemma cf_rowmulP (n : ℕ) (a : ℕ × ℕ) (B : List (ℕ × ℕ)) (j : ℕ) :
    cf (rowmulP n a B).1 (rowmulP n a B).2 j =
      ((List.range n).map fun k => cf a.1 a.2 k * cf (B.getD k (0, 0)).1 (B.getD k (0, 0)).2 j).sum := by
  unfold rowmulP
  rw [cf_rowmulP_aux n a B j (List.range n) (0, 0)]
  simp [cf_zero_zero]

lemma rowmulP_zero (n : ℕ) (B : List (ℕ × ℕ)) : rowmulP n (0, 0) B = (0, 0) := by
  unfold rowmulP
  have : ∀ (l : List ℕ), l.foldl (fun acc k =>
      ((acc.1 ^^^ (smul4 (cf (0, 0).1 (0, 0).2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).1),
       (acc.2 ^^^ (smul4 (cf (0, 0).1 (0, 0).2 k) (B.getD k (0, 0)).1 (B.getD k (0, 0)).2).2)))
      (0, 0) = (0, 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [List.foldl_cons]
      have h0 : cf (0 : ℕ) (0 : ℕ) k = GF4.z := by simp [cf]
      simp only [h0, smul4, Nat.zero_xor]
      exact ih
  exact this _

lemma listsum_range (f : ℕ → GF4) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem bitMatP_pmulP (n : ℕ) (A B : List (ℕ × ℕ)) :
    bitMatP n (pmulP n A B) = bitMatP n A * bitMatP n B := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [bitMatP, Matrix.of_apply, pmulP]
  have hrow : (A.map fun a => rowmulP n a B).getD i (0, 0) = rowmulP n (A.getD i (0, 0)) B := by
    by_cases h : (i : ℕ) < A.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
    · have h1 : A.getD i (0, 0) = (0, 0) := List.getD_eq_default _ _ (by omega)
      have h2 : (A.map fun a => rowmulP n a B).getD i (0, 0) = (0, 0) :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [h1, h2, rowmulP_zero]
  rw [hrow, cf_rowmulP, listsum_range]
  exact (Fin.sum_univ_eq_sum_range (fun k => cf (A.getD i (0, 0)).1 (A.getD i (0, 0)).2 k *
    cf (B.getD k (0, 0)).1 (B.getD k (0, 0)).2 j) n).symm

end CFSG.LeanEval.Ore.ExcResidue
