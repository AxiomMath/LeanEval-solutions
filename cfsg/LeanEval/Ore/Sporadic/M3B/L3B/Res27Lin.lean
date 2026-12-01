module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Linear algebra for `L3B` order `27`: the commutant of a Jordan matrix of type `(8, 4)`

`J0 = 1 + N0` is the Jordan matrix of type `(8, 4)` over `𝔽₃`, in the *interleaved* basis
`e₁, f₁, e₂, f₂, e₃, f₃, e₄, f₄, e₅, e₆, e₇, e₈`.  Any matrix commuting with `N0` is upper
triangular; hence an invertible `Y` commuting with `J0` and of `2`-power order satisfies `Y² = 1`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.L27

open Matrix Polynomial

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- the nilpotent Jordan matrix of type `(8, 4)` in the interleaved basis -/
def N0 : Matrix (Fin 12) (Fin 12) (ZMod 3) := Matrix.of ![
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- the Jordan matrix `1 + N0` -/
def J0 : Matrix (Fin 12) (Fin 12) (ZMod 3) := 1 + N0

-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0 in
/-- Any matrix commuting with the nilpotent Jordan matrix `N0` of type `(8,4)` is upper triangular
in the interleaved basis. -/
theorem upper_of_comm (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) (h : Y * N0 = N0 * Y) :
    Y.IsUpperTriangular := by
  have e0_0 : 0 = Y 2 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 0
  have e0_1 : 0 = Y 2 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 1
  have e0_2 : Y 0 0 = Y 2 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 2
  have e0_3 : Y 0 1 = Y 2 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 3
  have e0_4 : Y 0 2 = Y 2 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 4
  have e0_5 : Y 0 3 = Y 2 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 5
  have e0_6 : Y 0 4 = Y 2 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 6
  have e0_7 : Y 0 5 = Y 2 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 7
  have e0_8 : Y 0 6 = Y 2 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 8
  have e0_9 : Y 0 8 = Y 2 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 9
  have e0_10 : Y 0 9 = Y 2 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 10
  have e0_11 : Y 0 10 = Y 2 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 0) 11
  have e1_0 : 0 = Y 3 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 0
  have e1_1 : 0 = Y 3 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 1
  have e1_2 : Y 1 0 = Y 3 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 2
  have e1_3 : Y 1 1 = Y 3 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 3
  have e1_4 : Y 1 2 = Y 3 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 4
  have e1_5 : Y 1 3 = Y 3 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 5
  have e1_6 : Y 1 4 = Y 3 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 6
  have e1_7 : Y 1 5 = Y 3 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 7
  have e1_8 : Y 1 6 = Y 3 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 8
  have e1_9 : Y 1 8 = Y 3 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 9
  have e1_10 : Y 1 9 = Y 3 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 10
  have e1_11 : Y 1 10 = Y 3 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 1) 11
  have e2_0 : 0 = Y 4 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 0
  have e2_1 : 0 = Y 4 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 1
  have e2_2 : Y 2 0 = Y 4 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 2
  have e2_3 : Y 2 1 = Y 4 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 3
  have e2_4 : Y 2 2 = Y 4 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 4
  have e2_5 : Y 2 3 = Y 4 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 5
  have e2_6 : Y 2 4 = Y 4 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 6
  have e2_7 : Y 2 5 = Y 4 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 7
  have e2_8 : Y 2 6 = Y 4 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 8
  have e2_9 : Y 2 8 = Y 4 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 9
  have e2_10 : Y 2 9 = Y 4 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 10
  have e2_11 : Y 2 10 = Y 4 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 2) 11
  have e3_0 : 0 = Y 5 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 0
  have e3_1 : 0 = Y 5 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 1
  have e3_2 : Y 3 0 = Y 5 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 2
  have e3_3 : Y 3 1 = Y 5 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 3
  have e3_4 : Y 3 2 = Y 5 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 4
  have e3_5 : Y 3 3 = Y 5 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 5
  have e3_6 : Y 3 4 = Y 5 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 6
  have e3_7 : Y 3 5 = Y 5 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 7
  have e3_8 : Y 3 6 = Y 5 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 8
  have e3_9 : Y 3 8 = Y 5 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 9
  have e3_10 : Y 3 9 = Y 5 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 10
  have e3_11 : Y 3 10 = Y 5 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 3) 11
  have e4_0 : 0 = Y 6 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 0
  have e4_1 : 0 = Y 6 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 1
  have e4_2 : Y 4 0 = Y 6 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 2
  have e4_3 : Y 4 1 = Y 6 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 3
  have e4_4 : Y 4 2 = Y 6 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 4
  have e4_5 : Y 4 3 = Y 6 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 5
  have e4_6 : Y 4 4 = Y 6 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 6
  have e4_7 : Y 4 5 = Y 6 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 7
  have e4_8 : Y 4 6 = Y 6 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 8
  have e4_9 : Y 4 8 = Y 6 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 9
  have e4_10 : Y 4 9 = Y 6 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 10
  have e4_11 : Y 4 10 = Y 6 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 4) 11
  have e5_0 : 0 = Y 7 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 0
  have e5_1 : 0 = Y 7 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 1
  have e5_2 : Y 5 0 = Y 7 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 2
  have e5_3 : Y 5 1 = Y 7 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 3
  have e5_4 : Y 5 2 = Y 7 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 4
  have e5_5 : Y 5 3 = Y 7 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 5
  have e5_6 : Y 5 4 = Y 7 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 6
  have e5_7 : Y 5 5 = Y 7 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 7
  have e5_8 : Y 5 6 = Y 7 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 8
  have e5_9 : Y 5 8 = Y 7 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 9
  have e5_10 : Y 5 9 = Y 7 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 10
  have e5_11 : Y 5 10 = Y 7 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 5) 11
  have e6_0 : 0 = Y 8 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 0
  have e6_1 : 0 = Y 8 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 1
  have e6_2 : Y 6 0 = Y 8 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 2
  have e6_3 : Y 6 1 = Y 8 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 3
  have e6_4 : Y 6 2 = Y 8 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 4
  have e6_5 : Y 6 3 = Y 8 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 5
  have e6_6 : Y 6 4 = Y 8 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 6
  have e6_7 : Y 6 5 = Y 8 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 7
  have e6_8 : Y 6 6 = Y 8 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 8
  have e6_9 : Y 6 8 = Y 8 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 9
  have e6_10 : Y 6 9 = Y 8 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 10
  have e6_11 : Y 6 10 = Y 8 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 6) 11
  have e7_2 : Y 7 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 2
  have e7_3 : Y 7 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 3
  have e7_4 : Y 7 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 4
  have e7_5 : Y 7 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 5
  have e7_6 : Y 7 4 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 6
  have e7_7 : Y 7 5 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 7
  have e7_8 : Y 7 6 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 8
  have e7_9 : Y 7 8 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 9
  have e7_10 : Y 7 9 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 10
  have e7_11 : Y 7 10 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 7) 11
  have e8_0 : 0 = Y 9 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 0
  have e8_1 : 0 = Y 9 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 1
  have e8_2 : Y 8 0 = Y 9 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 2
  have e8_3 : Y 8 1 = Y 9 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 3
  have e8_4 : Y 8 2 = Y 9 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 4
  have e8_5 : Y 8 3 = Y 9 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 5
  have e8_6 : Y 8 4 = Y 9 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 6
  have e8_7 : Y 8 5 = Y 9 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 7
  have e8_8 : Y 8 6 = Y 9 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 8
  have e8_9 : Y 8 8 = Y 9 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 9
  have e8_10 : Y 8 9 = Y 9 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 10
  have e8_11 : Y 8 10 = Y 9 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 8) 11
  have e9_0 : 0 = Y 10 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 0
  have e9_1 : 0 = Y 10 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 1
  have e9_2 : Y 9 0 = Y 10 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 2
  have e9_3 : Y 9 1 = Y 10 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 3
  have e9_4 : Y 9 2 = Y 10 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 4
  have e9_5 : Y 9 3 = Y 10 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 5
  have e9_6 : Y 9 4 = Y 10 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 6
  have e9_7 : Y 9 5 = Y 10 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 7
  have e9_8 : Y 9 6 = Y 10 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 8
  have e9_9 : Y 9 8 = Y 10 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 9
  have e9_10 : Y 9 9 = Y 10 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 10
  have e9_11 : Y 9 10 = Y 10 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 9) 11
  have e10_0 : 0 = Y 11 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 0
  have e10_1 : 0 = Y 11 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 1
  have e10_2 : Y 10 0 = Y 11 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 2
  have e10_3 : Y 10 1 = Y 11 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 3
  have e10_4 : Y 10 2 = Y 11 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 4
  have e10_5 : Y 10 3 = Y 11 5 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 5
  have e10_6 : Y 10 4 = Y 11 6 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 6
  have e10_7 : Y 10 5 = Y 11 7 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 7
  have e10_8 : Y 10 6 = Y 11 8 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 8
  have e10_9 : Y 10 8 = Y 11 9 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 9
  have e10_10 : Y 10 9 = Y 11 10 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 10
  have e10_11 : Y 10 10 = Y 11 11 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 10) 11
  have e11_2 : Y 11 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 2
  have e11_3 : Y 11 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 3
  have e11_4 : Y 11 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 4
  have e11_5 : Y 11 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 5
  have e11_6 : Y 11 4 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 6
  have e11_7 : Y 11 5 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 7
  have e11_8 : Y 11 6 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 8
  have e11_9 : Y 11 8 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 9
  have e11_10 : Y 11 9 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 10
  have e11_11 : Y 11 10 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, N0] using congrFun (congrFun h 11) 11
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind

/-- Commuting with `J0 = 1 + N0` is the same as commuting with `N0`. -/
theorem comm_N0_of_comm_J0 (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) (h : Y * J0 = J0 * Y) :
    Y * N0 = N0 * Y := by
  have h' : Y * (1 + N0) = (1 + N0) * Y := h
  simp only [mul_add, add_mul, mul_one, one_mul] at h'
  exact add_left_cancel h'

/-- An upper triangular `Y ∈ GL₁₂(𝔽₃)` has characteristic polynomial dividing `(X² - 1)^12`. -/
theorem charpoly_dvd_sq (Y : GL (Fin 12) (ZMod 3))
    (hU : (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)).IsUpperTriangular) :
    (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)).charpoly ∣ ((X : (ZMod 3)[X]) ^ 2 - 1) ^ 12 := by
  rw [charpoly_of_isUpperTriangular _ hU]
  have hdet : (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)).det
      = ∏ i, (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) i i := det_of_isUpperTriangular hU
  have hne : (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit).ne_zero
  rw [hdet] at hne
  have hi : ∀ i, (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) i i ≠ 0 :=
    fun i h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have h1 : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide +revert
  calc ∏ i, ((X : (ZMod 3)[X]) - C ((Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) i i))
      ∣ ∏ _i : Fin 12, ((X : (ZMod 3)[X]) ^ 2 - 1) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro i _
        refine ⟨X + C ((Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) i i), ?_⟩
        have := h1 _ (hi i)
        have e : (C ((Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) i i)) *
            C ((Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) i i) = 1 := by
          rw [← C_mul, this, C_1]
        linear_combination e
    _ = _ := by simp

/-- an invertible matrix commuting with the Jordan matrix `J0` and of `2`-power order squares to `1`
-/
theorem sq_eq_one_of_comm (Y : GL (Fin 12) (ZMod 3))
    (hY : (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) * J0 = J0 * Y) (k : ℕ) (hk : Y ^ 2 ^ k = 1) :
    Y ^ 2 = 1 := by
  have hU := upper_of_comm _ (comm_N0_of_comm_J0 _ hY)
  obtain ⟨q, hq⟩ := charpoly_dvd_sq Y hU
  have hz : aeval (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) (((X : (ZMod 3)[X]) ^ 2 - 1) ^ 12) = 0 := by
    rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  simp only [map_pow, map_sub, aeval_X, map_one] at hz
  set S : Matrix (Fin 12) (Fin 12) (ZMod 3) := (Y : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2 with hS
  have h27 : S ^ 27 = 1 := by
    have e : S = 1 + (S - 1) := by abel
    have h3 : S ^ 3 ^ 3 = 1 ^ 3 ^ 3 + (S - 1) ^ 3 ^ 3 := by
      conv_lhs => rw [e]
      exact add_pow_char_pow_of_commute 3 3 (Commute.one_left _)
    have h0 : (S - 1) ^ 27 = 0 := by
      have : (S - 1) ^ 27 = (S - 1) ^ 12 * (S - 1) ^ 15 := by rw [← pow_add]
      rw [this, hz, zero_mul]
    rw [one_pow, show (3 : ℕ) ^ 3 = 27 by norm_num, h0, add_zero] at h3
    exact h3
  have h27' : (Y ^ 2) ^ 27 = 1 := Units.ext (by simpa [hS] using h27)
  have h2k : (Y ^ 2) ^ 2 ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hk, one_pow]
  have := (pow_gcd_eq_one (a := Y ^ 2)).2 ⟨h27', h2k⟩
  have hg : Nat.gcd 27 (2 ^ k) = 1 := Nat.Coprime.pow_right k (by norm_num)
  rwa [hg, pow_one] at this

end CFSG.LeanEval.Ore.M3B.L27
