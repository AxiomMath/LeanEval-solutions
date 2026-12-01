module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.GetD

/-!
# P7K: row-vector / matrix encodings by natural numbers

`bitvec c` is the `ZMod 2`-vector with the bits of `c`; `matOfRows R` the matrix whose `a`-th row
has the bits of `R[a]`; `XL m R c` the xor of the rows `R[a]`, `a < m`, with `c.testBit a`.
`vecMul_bitvec`: `bitvec c ᵥ* matOfRows R = bitvec (XL m R c)` (rows beyond `m` are zero).
-/

public section

namespace CFSG.LeanEval.Ore.P7K

open Finset

/-- the vector of bits of `c` -/
@[expose] def bitvec (c : ℕ) : Fin 4370 → ZMod 2 := fun a => if c.testBit a then 1 else 0

/-- the matrix with rows `R[a]` (bits) -/
@[expose] def matOfRows (R : List ℕ) : Matrix (Fin 4370) (Fin 4370) (ZMod 2) :=
  fun a b => if (R.getD a 0).testBit b then 1 else 0

/-- xor of the rows `R[a]`, `a < m`, selected by the bits of `c` -/
@[expose] def XL (m : ℕ) (R : List ℕ) (c : ℕ) : ℕ :=
  (List.range m).foldl (fun acc a => if c.testBit a then acc ^^^ R.getD a 0 else acc) 0

theorem bz_xor' (a b : Bool) :
    (if (a ^^ b) then (1 : ZMod 2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem XL_succ (m : ℕ) (R : List ℕ) (c : ℕ) :
    XL (m + 1) R c = if c.testBit m then XL m R c ^^^ R.getD m 0 else XL m R c := by
  unfold XL
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

theorem bz_XL (R : List ℕ) (c b : ℕ) : ∀ m : ℕ,
    (if (XL m R c).testBit b then (1 : ZMod 2) else 0) =
      ∑ a ∈ range m, (if c.testBit a then (1 : ZMod 2) else 0) *
        (if (R.getD a 0).testBit b then (1 : ZMod 2) else 0)
  | 0 => by simp [XL]
  | m + 1 => by
    rw [XL_succ, sum_range_succ, ← bz_XL R c b m]
    by_cases h : c.testBit m
    · simp only [h, if_true, Nat.testBit_xor, bz_xor', one_mul]
    · simp [h]

theorem vecMul_bitvec (R : List ℕ) (c m : ℕ) (hm : m ≤ 4370) (hR : R.length ≤ m) :
    Matrix.vecMul (bitvec c) (matOfRows R) = bitvec (XL m R c) := by
  funext b
  simp only [Matrix.vecMul, dotProduct, bitvec, matOfRows]
  rw [bz_XL R c b m, Fin.sum_univ_eq_sum_range
    (fun a => (if c.testBit a then (1 : ZMod 2) else 0) *
      (if (R.getD a 0).testBit b then (1 : ZMod 2) else 0)) 4370]
  symm
  apply sum_subset (range_subset_range.2 hm)
  intro a _ ha
  have : R.getD a 0 = 0 := List.getD_eq_default _ _ (by simp at ha; omega)
  rw [this, Nat.zero_testBit]
  simp

end CFSG.LeanEval.Ore.P7K
