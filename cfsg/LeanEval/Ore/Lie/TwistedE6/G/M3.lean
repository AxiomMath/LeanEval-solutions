module

public import LeanEval.Ore.Lie.TwistedE6.G.SL3Eig

/-!
# `3×3` matrices as 9-tuples (kernel-friendly) with `det`, `tr`, `m₂`, `mul`, `adj`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix

structure M3 (R : Type*) where
  a00 : R
  a01 : R
  a02 : R
  a10 : R
  a11 : R
  a12 : R
  a20 : R
  a21 : R
  a22 : R

namespace M3

variable {R : Type*} [CommRing R]

@[expose] def det3 (X : M3 R) : R :=
  X.a00 * (X.a11 * X.a22 - X.a12 * X.a21) - X.a01 * (X.a10 * X.a22 - X.a12 * X.a20) +
    X.a02 * (X.a10 * X.a21 - X.a11 * X.a20)

@[expose] def tr3 (X : M3 R) : R := X.a00 + X.a11 + X.a22

@[expose] def m23 (X : M3 R) : R :=
  X.a00 * X.a11 - X.a01 * X.a10 + (X.a00 * X.a22 - X.a02 * X.a20) + (X.a11 * X.a22 - X.a12 * X.a21)

@[expose] def mul3 (X Y : M3 R) : M3 R where
  a00 := X.a00 * Y.a00 + X.a01 * Y.a10 + X.a02 * Y.a20
  a01 := X.a00 * Y.a01 + X.a01 * Y.a11 + X.a02 * Y.a21
  a02 := X.a00 * Y.a02 + X.a01 * Y.a12 + X.a02 * Y.a22
  a10 := X.a10 * Y.a00 + X.a11 * Y.a10 + X.a12 * Y.a20
  a11 := X.a10 * Y.a01 + X.a11 * Y.a11 + X.a12 * Y.a21
  a12 := X.a10 * Y.a02 + X.a11 * Y.a12 + X.a12 * Y.a22
  a20 := X.a20 * Y.a00 + X.a21 * Y.a10 + X.a22 * Y.a20
  a21 := X.a20 * Y.a01 + X.a21 * Y.a11 + X.a22 * Y.a21
  a22 := X.a20 * Y.a02 + X.a21 * Y.a12 + X.a22 * Y.a22

@[expose] def adj3 (X : M3 R) : M3 R where
  a00 := X.a11 * X.a22 - X.a12 * X.a21
  a01 := X.a02 * X.a21 - X.a01 * X.a22
  a02 := X.a01 * X.a12 - X.a02 * X.a11
  a10 := X.a12 * X.a20 - X.a10 * X.a22
  a11 := X.a00 * X.a22 - X.a02 * X.a20
  a12 := X.a02 * X.a10 - X.a00 * X.a12
  a20 := X.a10 * X.a21 - X.a11 * X.a20
  a21 := X.a01 * X.a20 - X.a00 * X.a21
  a22 := X.a00 * X.a11 - X.a01 * X.a10

@[expose] def toMat (X : M3 R) : Matrix (Fin 3) (Fin 3) R :=
  !![X.a00, X.a01, X.a02; X.a10, X.a11, X.a12; X.a20, X.a21, X.a22]

@[expose] def ofMat (A : Matrix (Fin 3) (Fin 3) R) : M3 R :=
  ⟨A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2⟩

theorem toMat_ofMat (A : Matrix (Fin 3) (Fin 3) R) : toMat (ofMat A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem det_toMat (X : M3 R) : (toMat X).det = det3 X := by
  simp [toMat, det3, Matrix.det_fin_three]
  ring

theorem trace_toMat (X : M3 R) : (toMat X).trace = tr3 X := by
  simp [toMat, tr3, Matrix.trace_fin_three]

theorem m2_toMat {F : Type*} [Field F] (X : M3 F) : m2 (toMat X) = m23 X := by
  simp [toMat, m2, m23]

theorem toMat_mul (X Y : M3 R) : toMat (mul3 X Y) = toMat X * toMat Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMat, mul3, Matrix.mul_apply, Fin.sum_univ_three]

theorem toMat_mul_adj (X : M3 R) : toMat X * toMat (adj3 X) = det3 X • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMat, adj3, det3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem toMat_adj_mul (X : M3 R) : toMat (adj3 X) * toMat X = det3 X • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMat, adj3, det3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem tr3_adj (X : M3 R) : tr3 (adj3 X) = m23 X := by
  simp [tr3, adj3, m23]; ring

theorem m23_adj (X : M3 R) : m23 (adj3 X) = det3 X * tr3 X := by
  simp [m23, adj3, det3, tr3]; ring

/-- push a ring hom through the entries -/
@[expose] def map {S : Type*} [CommRing S] (f : R →+* S) (X : M3 R) : M3 S :=
  ⟨f X.a00, f X.a01, f X.a02, f X.a10, f X.a11, f X.a12, f X.a20, f X.a21, f X.a22⟩

theorem det3_map {S : Type*} [CommRing S] (f : R →+* S) (X : M3 R) : det3 (map f X) = f (det3 X) := by
  simp [det3, map]

theorem tr3_map {S : Type*} [CommRing S] (f : R →+* S) (X : M3 R) : tr3 (map f X) = f (tr3 X) := by
  simp [tr3, map]

theorem m23_map {S : Type*} [CommRing S] (f : R →+* S) (X : M3 R) : m23 (map f X) = f (m23 X) := by
  simp [m23, map]

theorem mul3_map {S : Type*} [CommRing S] (f : R →+* S) (X Y : M3 R) :
    mul3 (map f X) (map f Y) = map f (mul3 X Y) := by
  simp [mul3, map]

theorem adj3_map {S : Type*} [CommRing S] (f : R →+* S) (X : M3 R) :
    adj3 (map f X) = map f (adj3 X) := by
  simp [adj3, map]

end M3

end CFSG.LeanEval.Ore.TwistedE6Core
