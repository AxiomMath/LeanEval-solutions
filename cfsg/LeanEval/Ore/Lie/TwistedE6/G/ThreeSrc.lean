module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# ²E₆(3), node 1: the two source elements `(c₁, c₃)` of the class-product cover

* pair A: `c₁ = [[0,1],[-1,1]]` (order 6 in `SL₂(F₃)`), `c₃ = comp(0, 1+α)` (order 91 in `SL₃(F₉)`)
* pair B: `c₁ = [[0,1],[-1,0]]` (order 4), `c₃ = comp(0, α)` (order 80)

with `α² = α + 1` and `comp(t,m) = !![0,0,1; 1,0,-m; 0,1,t]` (characteristic polynomial `x³ - t x² + m x - 1`).
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- `[[0,1],[-1,1]]` -/
@[expose] def srcC1A : SL(2, F) := ⟨!![0, 1; -1, 1], by simp [Matrix.det_fin_two]⟩

/-- `[[0,1],[-1,0]]` -/
@[expose] def srcC1B : SL(2, F) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- the companion matrix of `x³ - t x² + m x - 1` -/
@[expose] def srcComp (t m : F) : SL(3, F) :=
  ⟨!![0, 0, 1; 1, 0, -m; 0, 1, t], by simp [Matrix.det_fin_three]⟩

@[expose] def srcC3A (α : F) : SL(3, F) := srcComp 0 (1 + α)
@[expose] def srcC3B (α : F) : SL(3, F) := srcComp 0 α

end CFSG.LeanEval.Ore.TwistedE6Core
