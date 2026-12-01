module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Words in three letters `A, B, Q` (with inverse flag)

A letter is `(i, s)` with `i < 3` selecting `x`, `y` or `z`, and `s = true` meaning the inverse.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

/-- A letter of a word over `A, B, Q`: index and inverse flag. -/
abbrev Letter : Type := Fin 3 × Bool

/-- Evaluate a word at `(x, y, z)`. -/
def evalW {G : Type*} [Group G] (x y z : G) (w : List Letter) : G :=
  (w.map fun l =>
    let g := if l.1 = 0 then x else if l.1 = 1 then y else z
    if l.2 then g⁻¹ else g).prod

@[simp] theorem evalW_nil {G : Type*} [Group G] (x y z : G) : evalW x y z [] = 1 := rfl

theorem evalW_cons {G : Type*} [Group G] (x y z : G) (l : Letter) (w : List Letter) :
    evalW x y z (l :: w) =
      (let g := if l.1 = 0 then x else if l.1 = 1 then y else z
       if l.2 then g⁻¹ else g) * evalW x y z w := by
  simp [evalW]

theorem map_evalW {G H : Type*} [Group G] [Group H] (f : G →* H) (x y z : G) (w : List Letter) :
    f (evalW x y z w) = evalW (f x) (f y) (f z) w := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [evalW_cons, evalW_cons, map_mul, ih]
    congr 1
    obtain ⟨i, s⟩ := l
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> cases s <;> simp [h0, h1]

theorem evalW_mem {G : Type*} [Group G] (K : Subgroup G) {x y z : G} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) (w : List Letter) : evalW x y z w ∈ K := by
  induction w with
  | nil => simp [K.one_mem]
  | cons l w ih =>
    rw [evalW_cons]
    refine K.mul_mem ?_ ih
    obtain ⟨i, s⟩ := l
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> cases s <;> simp [h0, h1, hx, hy, hz,
      K.inv_mem]

end CFSG.LeanEval.Ore.P5A
