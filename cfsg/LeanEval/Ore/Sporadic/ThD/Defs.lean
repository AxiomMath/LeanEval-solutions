module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum

/-!
# Th (Thompson group), Ore: the 48 conjugacy classes (data of `Th/CLASSDATA.md`)

Index `i : Fin 48` follows the ATLAS order `1a 2a 3a 3b 3c 4a 4b 5a 6a 6b 6c 7a 8a 8b 9a 9b 9c 10a 12a 12b 12c
12d 13a 14a 15a 15b 18a 18b 19a 20a 21a 24a 24b 24c 24d 27a 27b 27c 28a 30a 30b 31a 31b 36a 36b 36c 39a 39b`.
`ord i` is the element order and `cc i` the exact centraliser order.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

/-- element orders of the 48 classes -/
@[expose] def ord : Fin 48 → ℕ :=
  ![1, 2, 3, 3, 3, 4, 4, 5, 6, 6, 6, 7, 8, 8, 9, 9, 9, 10, 12, 12, 12, 12, 13, 14, 15, 15, 18, 18,
    19, 20, 21, 24, 24, 24, 24, 27, 27, 27, 28, 30, 30, 31, 31, 36, 36, 36, 39, 39]

/-- centraliser orders of the 48 classes -/
@[expose] def cc : Fin 48 → ℕ :=
  ![90745943887872000, 92897280, 12737088, 472392, 174960, 387072, 7680, 3000, 2160, 1728, 648,
    1176, 384, 96, 5832, 729, 162, 120, 288, 288, 108, 24, 39, 56, 30, 30, 72, 18, 19, 20, 21,
    24, 24, 24, 24, 27, 27, 27, 28, 30, 30, 31, 31, 36, 36, 36, 39, 39]

/-- conjugacy-invariant ranks `(n, rank ((r - 1)^n))` on the 248-dimensional module for the classes with
computed values (`3abc 4ab 6abc 12abcd`); `[]` = no invariant exported -/
@[expose] def rkTab : Fin 48 → List (ℕ × ℕ) := fun i =>
  match i.val with
  | 2 => [(1, 156)] | 3 => [(1, 162)] | 4 => [(1, 168)]
  | 5 => [(3, 56)] | 6 => [(3, 60)]
  | 8 => [(1, 208)] | 9 => [(1, 200)] | 10 => [(1, 204)]
  | 18 => [(1, 224)] | 19 => [(1, 224)] | 20 => [(1, 226)] | 21 => [(1, 228)]
  | _ => []

/-- the numeric class equation: `|Th| ≤ Σ |Th| / c_i` (it is an equality) -/
theorem class_sum : 90745943887872000 ≤ ∑ i : Fin 48, 90745943887872000 / cc i := by
  decide +kernel

end CFSG.LeanEval.Ore.ThD
