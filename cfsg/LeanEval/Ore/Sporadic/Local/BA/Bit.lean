module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Kernel-friendly `22 × 22` matrices over `F₂` as lists of row bitmasks

`bitM R` is the matrix whose `i`-th row has `j`-th entry the `j`-th bit of `R[i]`; `mulL` is the
product on row lists (structural recursion, so the kernel can evaluate it), with `bitM_mulL`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

local notation "Mt" => Matrix (Fin 22) (Fin 22) (ZMod 2)

/-- `v · R` for the row list `R` -/
@[expose] def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, v => (if v % 2 = 1 then r else 0) ^^^ actL rs (v / 2)

@[expose] def mulL (A B : List ℕ) : List ℕ := A.map (actL B)

@[expose] def idL : List ℕ := (List.range 22).map (1 <<< ·)

@[expose] def bitM (R : List ℕ) : Mt := Matrix.of fun i j => if (R.getD i 0).testBit j then 1 else 0

theorem actL_zero (B : List ℕ) : actL B 0 = 0 := by
  induction B with
  | nil => rfl
  | cons r rs ih => simp [actL, ih]

theorem actL_bit (B : List ℕ) : ∀ (v j : ℕ),
    (if (actL B v).testBit j then 1 else 0 : ZMod 2) =
      ∑ k ∈ Finset.range B.length, (if v.testBit k then 1 else 0) *
        (if (B.getD k 0).testBit j then 1 else 0) := by
  induction B with
  | nil => intro v j; simp [actL]
  | cons r rs ih =>
    intro v j
    rw [List.length_cons, Finset.sum_range_succ', actL, Nat.testBit_xor]
    have h1 : ∀ k, v.testBit (k + 1) = (v / 2).testBit k := fun k => Nat.testBit_succ v k
    have h0 : v.testBit 0 = decide (v % 2 = 1) := Nat.testBit_zero v
    simp only [h1, h0, List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih (v / 2) j]
    by_cases hv : v % 2 = 1 <;> by_cases hr : r.testBit j = true <;>
      by_cases hs : (actL rs (v / 2)).testBit j = true <;> simp [hv, hr, hs] <;> decide

theorem bitM_mulL (A B : List ℕ) (hB : B.length = 22) : bitM (mulL A B) = bitM A * bitM B := by
  ext i j
  rw [Matrix.mul_apply]
  have h : (mulL A B).getD i 0 = actL B (A.getD i 0) := by
    simp only [mulL, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases A[i]? <;> simp [actL_zero]
  simp only [bitM, Matrix.of_apply, h]
  rw [actL_bit, hB, Finset.sum_range]

theorem bitM_id : bitM idL = 1 := by
  have h : ∀ i j : Fin 22, (if (idL.getD i 0).testBit j then (1 : ZMod 2) else 0) =
      if i = j then 1 else 0 := by decide +kernel
  ext i j
  rw [Matrix.one_apply]
  exact h i j

theorem length_mulL (A B : List ℕ) : (mulL A B).length = A.length := by simp [mulL]

end CFSG.LeanEval.Ore.Sporadic.Local.BA
