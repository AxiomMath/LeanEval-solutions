module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# Integral roots for the tetrahedral Tits representation

The four matrices below are the simple reflections for the Coxeter graph
with edges `03`, `12`, `13`, and `23`.  This file records the elementary
integral root arithmetic needed to recognize their image as the associated
Coxeter group.
-/

namespace Submission.TetrahedralTitsRoots

open Matrix

abbrev Coordinates := Fin 4 → ℤ
abbrev IntegralMatrix := Matrix (Fin 4) (Fin 4) ℤ

/-- The four simple reflection matrices, in the coordinate convention used
by `EisensteinTitsIntertwiner`. -/
def simpleMatrix : Fin 4 → IntegralMatrix :=
  ![
    ![![-1, 0, 0, 1],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1]],
    ![![1, 0, 0, 0],
      ![0, -1, 1, 1],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1]],
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 1, -1, 1],
      ![0, 0, 0, 1]],
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![1, 1, 1, -1]]
  ]

/-- The action of a simple reflection on a coordinate vector. -/
def reflect (i : Fin 4) (v : Coordinates) : Coordinates :=
  simpleMatrix i *ᵥ v

/-- The integral quadratic form preserved by the tetrahedral reflections. -/
def rootQuadratic (v : Coordinates) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
    v 0 * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3

/-- A coordinate vector lies in the closed positive root cone. -/
def Nonnegative (v : Coordinates) : Prop := ∀ i, 0 ≤ v i

/-- A coordinate vector lies in the closed negative root cone. -/
def Nonpositive (v : Coordinates) : Prop := ∀ i, v i ≤ 0

/-- The simple root with index `i`. -/
def basisRoot (i : Fin 4) : Coordinates :=
  fun j ↦ if j = i then 1 else 0

theorem simpleMatrix_mul_self (i : Fin 4) :
    simpleMatrix i * simpleMatrix i = 1 := by
  fin_cases i <;> decide

theorem simpleMatrix_det (i : Fin 4) : (simpleMatrix i).det = -1 := by
  fin_cases i <;> decide

@[simp] theorem reflect_reflect (i : Fin 4) (v : Coordinates) :
    reflect i (reflect i v) = v := by
  rw [reflect, reflect, Matrix.mulVec_mulVec, simpleMatrix_mul_self]
  simp

@[simp] theorem rootQuadratic_basisRoot (i : Fin 4) :
    rootQuadratic (basisRoot i) = 1 := by
  fin_cases i <;> decide

@[simp] theorem reflect_basisRoot (i : Fin 4) :
    reflect i (basisRoot i) = -basisRoot i := by
  fin_cases i <;> decide

def matrixZero : IntegralMatrix := fun j k ↦
  if j = 0 then
    if k = 0 then -1 else if k = 3 then 1 else 0
  else if k = j then 1 else 0

def matrixOne : IntegralMatrix := fun j k ↦
  if j = 1 then
    if k = 1 then -1 else if k = 2 ∨ k = 3 then 1 else 0
  else if k = j then 1 else 0

def matrixTwo : IntegralMatrix := fun j k ↦
  if j = 2 then
    if k = 2 then -1 else if k = 1 ∨ k = 3 then 1 else 0
  else if k = j then 1 else 0

def matrixThree : IntegralMatrix := fun j k ↦
  if j = 3 then
    if k = 3 then -1 else 1
  else if k = j then 1 else 0

private theorem simpleMatrix_zero : simpleMatrix 0 = matrixZero := by decide
private theorem simpleMatrix_one : simpleMatrix 1 = matrixOne := by decide
private theorem simpleMatrix_two : simpleMatrix 2 = matrixTwo := by decide
private theorem simpleMatrix_three : simpleMatrix 3 = matrixThree := by decide

private theorem reflect_zero (v : Coordinates) :
    reflect 0 v = ![-v 0 + v 3, v 1, v 2, v 3] := by
  unfold reflect
  rw [simpleMatrix_zero]
  funext j
  fin_cases j <;>
    simp [matrixZero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem reflect_one (v : Coordinates) :
    reflect 1 v = ![v 0, -v 1 + v 2 + v 3, v 2, v 3] := by
  unfold reflect
  rw [simpleMatrix_one]
  funext j
  fin_cases j <;>
    simp [matrixOne, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem reflect_two (v : Coordinates) :
    reflect 2 v = ![v 0, v 1, v 1 - v 2 + v 3, v 3] := by
  unfold reflect
  rw [simpleMatrix_two]
  funext j
  fin_cases j <;>
    simp [matrixTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem reflect_three (v : Coordinates) :
    reflect 3 v = ![v 0, v 1, v 2, v 0 + v 1 + v 2 - v 3] := by
  unfold reflect
  rw [simpleMatrix_three]
  funext j
  fin_cases j <;>
    simp [matrixThree, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem reflect_zero_coordinates (v : Coordinates) :
    reflect 0 v = ![-v 0 + v 3, v 1, v 2, v 3] :=
  reflect_zero v

theorem reflect_one_coordinates (v : Coordinates) :
    reflect 1 v = ![v 0, -v 1 + v 2 + v 3, v 2, v 3] :=
  reflect_one v

theorem reflect_two_coordinates (v : Coordinates) :
    reflect 2 v = ![v 0, v 1, v 1 - v 2 + v 3, v 3] :=
  reflect_two v

theorem reflect_three_coordinates (v : Coordinates) :
    reflect 3 v = ![v 0, v 1, v 2, v 0 + v 1 + v 2 - v 3] :=
  reflect_three v

/-- Each of the four simple reflections preserves the root quadratic form. -/
theorem rootQuadratic_reflect (i : Fin 4) (v : Coordinates) :
    rootQuadratic (reflect i v) = rootQuadratic v := by
  fin_cases i
  · change rootQuadratic (reflect 0 v) = rootQuadratic v
    rw [reflect_zero]
    change
      (-v 0 + v 3) ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          (-v 0 + v 3) * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3
    ring
  · change rootQuadratic (reflect 1 v) = rootQuadratic v
    rw [reflect_one]
    change
      v 0 ^ 2 + (-v 1 + v 2 + v 3) ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - (-v 1 + v 2 + v 3) * v 2 -
          (-v 1 + v 2 + v 3) * v 3 - v 2 * v 3 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3
    ring
  · change rootQuadratic (reflect 2 v) = rootQuadratic v
    rw [reflect_two]
    change
      v 0 ^ 2 + v 1 ^ 2 + (v 1 - v 2 + v 3) ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - v 1 * (v 1 - v 2 + v 3) - v 1 * v 3 -
          (v 1 - v 2 + v 3) * v 3 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3
    ring
  · change rootQuadratic (reflect 3 v) = rootQuadratic v
    rw [reflect_three]
    change
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 + v 1 + v 2 - v 3) ^ 2 -
          v 0 * (v 0 + v 1 + v 2 - v 3) - v 1 * v 2 -
          v 1 * (v 0 + v 1 + v 2 - v 3) -
          v 2 * (v 0 + v 1 + v 2 - v 3) =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3
    ring

private theorem rootEquation_neg
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1) :
    (-a) ^ 2 + (-b) ^ 2 + (-c) ^ 2 + (-d) ^ 2 -
      (-a) * (-d) - (-b) * (-c) - (-b) * (-d) - (-c) * (-d) = 1 := by
  nlinarith

private theorem opposite_zero_one_impossible
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1)
    (ha : a < 0) (hb : 0 < b) : False := by
  have ha' : a ≤ -1 := by omega
  have hb' : 1 ≤ b := by omega
  have hab : a * b ≤ -1 := by
    calc
      a * b ≤ (-1) * b := Int.mul_le_mul_of_nonneg_right ha' (by omega)
      _ ≤ -1 := by omega
  let u := 3 * c - a - 3 * b
  let v := 3 * d - 2 * a - 3 * b
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v), sq_nonneg a]

private theorem opposite_zero_two_impossible
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1)
    (ha : a < 0) (hc : 0 < c) : False := by
  have ha' : a ≤ -1 := by omega
  have hc' : 1 ≤ c := by omega
  have hac : a * c ≤ -1 := by
    calc
      a * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right ha' (by omega)
      _ ≤ -1 := by omega
  let u := 3 * b - a - 3 * c
  let v := 3 * d - 2 * a - 3 * c
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v), sq_nonneg a]

private theorem opposite_zero_three_impossible
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1)
    (ha : a < 0) (hd : 0 < d) : False := by
  have ha' : a ≤ -1 := by omega
  have hd' : 1 ≤ d := by omega
  have had : a * d ≤ -1 := by
    calc
      a * d ≤ (-1) * d := Int.mul_le_mul_of_nonneg_right ha' (by omega)
      _ ≤ -1 := by omega
  let u := b - d
  let v := c - d
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v), sq_nonneg a]

private theorem opposite_one_two_impossible
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1)
    (hb : b < 0) (hc : 0 < c) : False := by
  have hb' : b ≤ -1 := by omega
  have hc' : 1 ≤ c := by omega
  have hbc : b * c ≤ -1 := by
    calc
      b * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right hb' (by omega)
      _ ≤ -1 := by omega
  let u := 3 * a - b - c
  let v := 3 * d - 2 * b - 2 * c
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v),
    sq_nonneg b, sq_nonneg c]

private theorem opposite_one_three_impossible
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1)
    (hb : b < 0) (hd : 0 < d) : False := by
  have hb' : b ≤ -1 := by omega
  have hd' : 1 ≤ d := by omega
  have hbd : b * d ≤ -1 := by
    calc
      b * d ≤ (-1) * d := Int.mul_le_mul_of_nonneg_right hb' (by omega)
      _ ≤ -1 := by omega
  let u := 2 * a - d
  let v := 2 * c - b - d
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg b, sq_nonneg d]

private theorem opposite_two_three_impossible
    {a b c d : ℤ}
    (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      a * d - b * c - b * d - c * d = 1)
    (hc : c < 0) (hd : 0 < d) : False := by
  have hc' : c ≤ -1 := by omega
  have hd' : 1 ≤ d := by omega
  have hcd : c * d ≤ -1 := by
    calc
      c * d ≤ (-1) * d := Int.mul_le_mul_of_nonneg_right hc' (by omega)
      _ ≤ -1 := by omega
  let u := 2 * a - d
  let v := 2 * b - c - d
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg c, sq_nonneg d]

/-- Every integral vector of root norm one is sign-coherent.  Integrality is
essential here: opposite strict signs force the quadratic form to exceed
one. -/
theorem signCoherent_of_rootQuadratic_eq_one
    (v : Coordinates) (hq : rootQuadratic v = 1) :
    Nonnegative v ∨ Nonpositive v := by
  by_cases hnonneg : Nonnegative v
  · exact Or.inl hnonneg
  · right
    intro i
    by_contra hi
    have hi_pos : 0 < v i := by omega
    simp only [Nonnegative, not_forall] at hnonneg
    obtain ⟨j, hj⟩ := hnonneg
    have hj_neg : v j < 0 := by omega
    have hq' :
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 3 - v 1 * v 2 - v 1 * v 3 - v 2 * v 3 = 1 := hq
    fin_cases i
    · change 0 < v 0 at hi_pos
      fin_cases j
      · change v 0 < 0 at hj_neg
        omega
      · change v 1 < 0 at hj_neg
        exact opposite_zero_one_impossible
          (a := -v 0) (b := -v 1) (c := -v 2) (d := -v 3)
          (rootEquation_neg hq') (by omega) (by omega)
      · change v 2 < 0 at hj_neg
        exact opposite_zero_two_impossible
          (a := -v 0) (b := -v 1) (c := -v 2) (d := -v 3)
          (rootEquation_neg hq') (by omega) (by omega)
      · change v 3 < 0 at hj_neg
        exact opposite_zero_three_impossible
          (a := -v 0) (b := -v 1) (c := -v 2) (d := -v 3)
          (rootEquation_neg hq') (by omega) (by omega)
    · change 0 < v 1 at hi_pos
      fin_cases j
      · change v 0 < 0 at hj_neg
        exact opposite_zero_one_impossible hq' hj_neg hi_pos
      · change v 1 < 0 at hj_neg
        omega
      · change v 2 < 0 at hj_neg
        exact opposite_one_two_impossible
          (a := -v 0) (b := -v 1) (c := -v 2) (d := -v 3)
          (rootEquation_neg hq') (by omega) (by omega)
      · change v 3 < 0 at hj_neg
        exact opposite_one_three_impossible
          (a := -v 0) (b := -v 1) (c := -v 2) (d := -v 3)
          (rootEquation_neg hq') (by omega) (by omega)
    · change 0 < v 2 at hi_pos
      fin_cases j
      · change v 0 < 0 at hj_neg
        exact opposite_zero_two_impossible hq' hj_neg hi_pos
      · change v 1 < 0 at hj_neg
        exact opposite_one_two_impossible hq' hj_neg hi_pos
      · change v 2 < 0 at hj_neg
        omega
      · change v 3 < 0 at hj_neg
        exact opposite_two_three_impossible
          (a := -v 0) (b := -v 1) (c := -v 2) (d := -v 3)
          (rootEquation_neg hq') (by omega) (by omega)
    · change 0 < v 3 at hi_pos
      fin_cases j
      · change v 0 < 0 at hj_neg
        exact opposite_zero_three_impossible hq' hj_neg hi_pos
      · change v 1 < 0 at hj_neg
        exact opposite_one_three_impossible hq' hj_neg hi_pos
      · change v 2 < 0 at hj_neg
        exact opposite_two_three_impossible hq' hj_neg hi_pos
      · change v 3 < 0 at hj_neg
        omega

/-- A simple reflection takes a nonnegative norm-one root into the negative
cone exactly when that root is the corresponding simple root. -/
theorem nonpositive_reflect_iff_eq_basisRoot
    (i : Fin 4) (v : Coordinates) (hv : Nonnegative v)
    (hq : rootQuadratic v = 1) :
    Nonpositive (reflect i v) ↔ v = basisRoot i := by
  constructor
  · intro href
    fin_cases i
    · have h1 : v 1 = 0 := by
        have hp := hv 1
        have hn : (reflect 0 v) 1 ≤ 0 := href 1
        rw [reflect_zero] at hn
        change v 1 ≤ 0 at hn
        omega
      have h2 : v 2 = 0 := by
        have hp := hv 2
        have hn : (reflect 0 v) 2 ≤ 0 := href 2
        rw [reflect_zero] at hn
        change v 2 ≤ 0 at hn
        omega
      have h3 : v 3 = 0 := by
        have hp := hv 3
        have hn : (reflect 0 v) 3 ≤ 0 := href 3
        rw [reflect_zero] at hn
        change v 3 ≤ 0 at hn
        omega
      have h0 : v 0 = 1 := by
        have hp := hv 0
        simp [rootQuadratic, h1, h2, h3] at hq
        rcases hq with hq | hq <;> omega
      funext j
      fin_cases j <;> simp [basisRoot, h0, h1, h2, h3]
    · have h0 : v 0 = 0 := by
        have hp := hv 0
        have hn : (reflect 1 v) 0 ≤ 0 := href 0
        rw [reflect_one] at hn
        change v 0 ≤ 0 at hn
        omega
      have h2 : v 2 = 0 := by
        have hp := hv 2
        have hn : (reflect 1 v) 2 ≤ 0 := href 2
        rw [reflect_one] at hn
        change v 2 ≤ 0 at hn
        omega
      have h3 : v 3 = 0 := by
        have hp := hv 3
        have hn : (reflect 1 v) 3 ≤ 0 := href 3
        rw [reflect_one] at hn
        change v 3 ≤ 0 at hn
        omega
      have h1 : v 1 = 1 := by
        have hp := hv 1
        simp [rootQuadratic, h0, h2, h3] at hq
        rcases hq with hq | hq <;> omega
      funext j
      fin_cases j <;> simp [basisRoot, h0, h1, h2, h3]
    · have h0 : v 0 = 0 := by
        have hp := hv 0
        have hn : (reflect 2 v) 0 ≤ 0 := href 0
        rw [reflect_two] at hn
        change v 0 ≤ 0 at hn
        omega
      have h1 : v 1 = 0 := by
        have hp := hv 1
        have hn : (reflect 2 v) 1 ≤ 0 := href 1
        rw [reflect_two] at hn
        change v 1 ≤ 0 at hn
        omega
      have h3 : v 3 = 0 := by
        have hp := hv 3
        have hn : (reflect 2 v) 3 ≤ 0 := href 3
        rw [reflect_two] at hn
        change v 3 ≤ 0 at hn
        omega
      have h2 : v 2 = 1 := by
        have hp := hv 2
        simp [rootQuadratic, h0, h1, h3] at hq
        rcases hq with hq | hq <;> omega
      funext j
      fin_cases j <;> simp [basisRoot, h0, h1, h2, h3]
    · have h0 : v 0 = 0 := by
        have hp := hv 0
        have hn : (reflect 3 v) 0 ≤ 0 := href 0
        rw [reflect_three] at hn
        change v 0 ≤ 0 at hn
        omega
      have h1 : v 1 = 0 := by
        have hp := hv 1
        have hn : (reflect 3 v) 1 ≤ 0 := href 1
        rw [reflect_three] at hn
        change v 1 ≤ 0 at hn
        omega
      have h2 : v 2 = 0 := by
        have hp := hv 2
        have hn : (reflect 3 v) 2 ≤ 0 := href 2
        rw [reflect_three] at hn
        change v 2 ≤ 0 at hn
        omega
      have h3 : v 3 = 1 := by
        have hp := hv 3
        simp [rootQuadratic, h0, h1, h2] at hq
        rcases hq with hq | hq <;> omega
      funext j
      fin_cases j <;> simp [basisRoot, h0, h1, h2, h3]
  · rintro rfl
    rw [reflect_basisRoot]
    intro j
    by_cases hji : j = i <;> simp [basisRoot, hji]

/-- Equivalently, away from its own simple root, a simple reflection keeps
a nonnegative norm-one root in the nonnegative cone. -/
theorem nonnegative_reflect_of_ne_basisRoot
    (i : Fin 4) (v : Coordinates) (hv : Nonnegative v)
    (hq : rootQuadratic v = 1) (hne : v ≠ basisRoot i) :
    Nonnegative (reflect i v) := by
  have hq' : rootQuadratic (reflect i v) = 1 := by
    rw [rootQuadratic_reflect, hq]
  rcases signCoherent_of_rootQuadratic_eq_one (reflect i v) hq' with hp | hn
  · exact hp
  · exact (hne ((nonpositive_reflect_iff_eq_basisRoot i v hv hq).mp hn)).elim

end Submission.TetrahedralTitsRoots
