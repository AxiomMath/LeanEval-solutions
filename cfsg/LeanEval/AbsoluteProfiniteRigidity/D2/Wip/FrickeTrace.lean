module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps

@[expose] public section

namespace Submission.FrickeTrace

open Matrix

/-- The trace of the square of a two-by-two matrix. -/
theorem trace_sq_fin_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp only [pow_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- The trace of the cube of a two-by-two matrix. -/
theorem trace_cube_fin_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 3).trace = A.trace ^ 3 - 3 * A.det * A.trace := by
  rw [show A ^ 3 = A * A * A by simp [pow_succ, pow_two]]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Cayley--Hamilton in coordinates for a two-by-two matrix. -/
theorem cayley_hamilton_fin_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 - A.trace • A + Matrix.scalar (Fin 2) A.det = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.det_fin_two, Matrix.scalar_apply] <;> ring

/-- Cayley--Hamilton specialized to determinant one. -/
theorem sq_eq_trace_smul_sub_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    A ^ 2 = A.trace • A - 1 := by
  have h := cayley_hamilton_fin_two A
  have hs : Matrix.scalar (Fin 2) (1 : R) =
      (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rw [hdet, hs] at h
  calc
    A ^ 2 = (A ^ 2 - A.trace • A + 1) + (A.trace • A - 1) := by
      abel
    _ = A.trace • A - 1 := by rw [h]; simp

/-- The fifth power of a determinant-one matrix as a linear expression in
the matrix and the identity. -/
theorem pow_five_formula {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    A ^ 5 = (A.trace ^ 4 - 3 * A.trace ^ 2 + 1) • A +
      Matrix.scalar (Fin 2) (2 * A.trace - A.trace ^ 3) := by
  let t : R := A.trace
  have h2 : A ^ 2 = t • A - 1 := by
    simpa only [t] using sq_eq_trace_smul_sub_one A hdet
  have h3 : A ^ 3 = (t ^ 2 - 1) • A - t •
      (1 : Matrix (Fin 2) (Fin 2) R) := by
    calc
      A ^ 3 = A ^ 2 * A := by rw [pow_succ]
      _ = (t • A - 1) * A := by rw [h2]
      _ = t • (A * A) - A := by
        rw [sub_mul, Matrix.smul_mul, one_mul]
      _ = t • A ^ 2 - A := by simp [pow_two]
      _ = t • (t • A - 1) - A := by rw [h2]
      _ = (t ^ 2 - 1) • A - t • 1 := by module
  have h4 : A ^ 4 = (t ^ 3 - 2 * t) • A + (1 - t ^ 2) •
      (1 : Matrix (Fin 2) (Fin 2) R) := by
    calc
      A ^ 4 = A ^ 3 * A := by rw [pow_succ]
      _ = ((t ^ 2 - 1) • A - t • 1) * A := by rw [h3]
      _ = (t ^ 2 - 1) • (A * A) - t • A := by
        rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
      _ = (t ^ 2 - 1) • A ^ 2 - t • A := by simp [pow_two]
      _ = (t ^ 2 - 1) • (t • A - 1) - t • A := by rw [h2]
      _ = (t ^ 3 - 2 * t) • A + (1 - t ^ 2) • 1 := by module
  have h5 : A ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • A +
      (2 * t - t ^ 3) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    calc
      A ^ 5 = A ^ 4 * A := by rw [pow_succ]
      _ = ((t ^ 3 - 2 * t) • A + (1 - t ^ 2) • 1) * A := by rw [h4]
      _ = (t ^ 3 - 2 * t) • (A * A) + (1 - t ^ 2) • A := by
        rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
      _ = (t ^ 3 - 2 * t) • A ^ 2 + (1 - t ^ 2) • A := by simp [pow_two]
      _ = (t ^ 3 - 2 * t) • (t • A - 1) + (1 - t ^ 2) • A := by rw [h2]
      _ = (t ^ 4 - 3 * t ^ 2 + 1) • A + (2 * t - t ^ 3) • 1 := by module
  calc
    A ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • A +
        (2 * t - t ^ 3) • (1 : Matrix (Fin 2) (Fin 2) R) := h5
    _ = (A.trace ^ 4 - 3 * A.trace ^ 2 + 1) • A +
        Matrix.scalar (Fin 2) (2 * A.trace - A.trace ^ 3) := by
      subst t
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- A root of the exceptional quadratic gives a fifth-order matrix. -/
theorem pow_five_eq_one_of_trace_sq_add_trace_sub_one_eq_zero
    {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : A.det = 1) (htrace : A.trace ^ 2 + A.trace - 1 = 0) :
    A ^ 5 = 1 := by
  rw [pow_five_formula A hdet]
  have hA : A.trace ^ 4 - 3 * A.trace ^ 2 + 1 = 0 := by
    linear_combination (A.trace ^ 2 - A.trace - 1) * htrace
  have hI : 2 * A.trace - A.trace ^ 3 = 1 := by
    linear_combination (-A.trace + 1) * htrace
  rw [hA, hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- The Fricke relation written in the twelve entries of three matrices. -/
theorem fricke_coordinates {R : Type*} [CommRing R]
    (a b c d e f g h i j k l : R)
    (hA : a * d - b * c = 1)
    (hB : e * h - f * g = 1)
    (hC : i * l - j * k = 1) :
    let tA := a + d
    let tB := e + h
    let tC := i + l
    let tAB := a * e + b * g + (c * f + d * h)
    let tAC := a * i + b * k + (c * j + d * l)
    let tBC := e * i + f * k + (g * j + h * l)
    let tABC := (a * e + b * g) * i + (a * f + b * h) * k +
      ((c * e + d * g) * j + (c * f + d * h) * l)
    tABC ^ 2 - (tA * tBC + tB * tAC + tC * tAB - tA * tB * tC) * tABC +
      (tA ^ 2 + tB ^ 2 + tC ^ 2 + tAB ^ 2 + tAC ^ 2 + tBC ^ 2 +
        tAB * tAC * tBC - tA * tB * tAB - tA * tC * tAC -
        tB * tC * tBC - 4) = 0 := by
  dsimp only
  linear_combination
    (e ^ 2 * i * l - e ^ 2 - e * f * i * k + e * f * k * l -
      e * g * i * j + e * g * j * l + e * h * i ^ 2 -
      2 * e * h * i * l + e * h * l ^ 2 - f ^ 2 * k ^ 2 +
      f * h * i * k - f * h * k * l - g ^ 2 * j ^ 2 +
      g * h * i * j - g * h * j * l + h ^ 2 * i * l - h ^ 2 -
      i ^ 2 - l ^ 2 + 2) * hA +
    (a ^ 2 * i * l - a ^ 2 - a * b * i * k + a * b * k * l -
      a * c * i * j + a * c * j * l - b ^ 2 * k ^ 2 +
      b * c * i ^ 2 - 2 * b * c * i * l + b * c * l ^ 2 +
      b * d * i * k - b * d * k * l - c ^ 2 * j ^ 2 +
      c * d * i * j - c * d * j * l + d ^ 2 * i * l - d ^ 2 -
      2 * i * l + 2) * hB +
    (a ^ 2 * f * g - a * b * e * g + a * b * g * h -
      a * c * e * f + a * c * f * h - b ^ 2 * g ^ 2 +
      b * c * e ^ 2 - 2 * b * c * f * g + b * c * h ^ 2 -
      2 * b * c + b * d * e * g - b * d * g * h -
      c ^ 2 * f ^ 2 + c * d * e * f - c * d * f * h +
      d ^ 2 * f * g - 2 * f * g) * hC

/-- The Fricke relation for three determinant-one matrices. -/
theorem fricke_trace {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 2) (Fin 2) R)
    (hA : A.det = 1) (hB : B.det = 1) (hC : C.det = 1) :
    let a := A.trace
    let b := B.trace
    let c := C.trace
    let d := (A * B).trace
    let e := (A * C).trace
    let f := (B * C).trace
    let g := (A * B * C).trace
    g ^ 2 - (a * f + b * e + c * d - a * b * c) * g +
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 +
        d * e * f - a * b * d - a * c * e - b * c * f - 4) = 0 := by
  have hA' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hA
  have hB' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hB
  have hC' : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hC
  simpa only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using
    (fricke_coordinates
      (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (B 0 0) (B 0 1) (B 1 0) (B 1 1)
      (C 0 0) (C 0 1) (C 1 0) (C 1 1) hA' hB' hC')

/-- Fricke's relation for special-linear matrices. -/
theorem fricke_trace_specialLinear {R : Type*} [CommRing R]
    (A B C : Matrix.SpecialLinearGroup (Fin 2) R) :
    let a := (A : Matrix (Fin 2) (Fin 2) R).trace
    let b := (B : Matrix (Fin 2) (Fin 2) R).trace
    let c := (C : Matrix (Fin 2) (Fin 2) R).trace
    let d := ((A * B : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace
    let e := ((A * C : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace
    let f := ((B * C : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace
    let g := ((A * B * C : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace
    g ^ 2 - (a * f + b * e + c * d - a * b * c) * g +
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 +
        d * e * f - a * b * d - a * c * e - b * c * f - 4) = 0 := by
  simpa only [Matrix.SpecialLinearGroup.coe_mul] using
    (fricke_trace
      (A : Matrix (Fin 2) (Fin 2) R)
      (B : Matrix (Fin 2) (Fin 2) R)
      (C : Matrix (Fin 2) (Fin 2) R) A.2 B.2 C.2)

/-- With the five Section 7 trace coordinates normalized, Fricke's relation
is the Eisenstein quadratic. -/
theorem fricke_trace_section7 {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 2) (Fin 2) R)
    (hA : A.det = 1) (hB : B.det = 1) (hC : C.det = 1)
    (htA : A.trace = 1) (htB : B.trace = 0) (htC : C.trace = 0)
    (htAB : (A * B).trace = -1) (htAC : (A * C).trace = -1)
    (htBC : (B * C).trace = 1) :
    (A * B * C).trace ^ 2 - (A * B * C).trace + 1 = 0 := by
  have h := fricke_trace A B C hA hB hC
  dsimp only at h
  rw [htA, htB, htC, htAB, htAC, htBC] at h
  ring_nf at h ⊢
  exact h

/-- Two roots of the Eisenstein quadratic agree or are conjugate. -/
theorem eq_root_or_conjugate_root {R : Type*} [CommRing R] [IsDomain R]
    {x y : R} (hx : x ^ 2 - x + 1 = 0) (hy : y ^ 2 - y + 1 = 0) :
    y = x ∨ y = 1 - x := by
  have hfactor : (y - x) * (y + x - 1) = 0 := by
    linear_combination hy - hx
  rcases mul_eq_zero.mp hfactor with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h

end Submission.FrickeTrace
