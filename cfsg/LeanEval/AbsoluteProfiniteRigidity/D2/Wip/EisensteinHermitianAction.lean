module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationGenerators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# The integral Hermitian action of the Eisenstein Bianchi group

The action `H ↦ A H Aᴴ` of an Eisenstein special-linear matrix preserves
the rank-four lattice of two-by-two Hermitian matrices.  This file gives
that lattice literal integral coordinates and packages the action as a
group representation.  The three final formulas are the finite bridge to
the geometric representation of the tetrahedral Coxeter group.
-/

namespace Submission.EisensteinHermitianAction

open Matrix
open Submission
open Submission.BianchiPresentationGenerators

noncomputable section

abbrev E := EisensteinInt
abbrev SL2E := Matrix.SpecialLinearGroup (Fin 2) E
abbrev HermitianCoordinates := Fin 4 → ℤ

/-- Integral coordinates `(r,s,a,b)` represent the Hermitian matrix
`[[r, a+bθ], [a+b(1-θ), s]]`. -/
def hermitianMatrix (v : HermitianCoordinates) :
    Matrix (Fin 2) (Fin 2) E :=
  !![(v 0 : E), (⟨v 2, v 3⟩ : E);
    star (⟨v 2, v 3⟩ : E), (v 1 : E)]

/-- Read the four integral coordinates used by `hermitianMatrix`. -/
def hermitianCoordinates (H : Matrix (Fin 2) (Fin 2) E) :
    HermitianCoordinates :=
  ![(H 0 0).re, (H 1 1).re, (H 0 1).re, (H 0 1).im]

@[simp] theorem hermitianCoordinates_hermitianMatrix
    (v : HermitianCoordinates) :
    hermitianCoordinates (hermitianMatrix v) = v := by
  funext i
  fin_cases i <;> simp [hermitianCoordinates, hermitianMatrix]

theorem hermitianMatrix_injective : Function.Injective hermitianMatrix := by
  intro v w h
  rw [← hermitianCoordinates_hermitianMatrix v,
    ← hermitianCoordinates_hermitianMatrix w, h]

@[simp] theorem hermitianMatrix_zero :
    hermitianMatrix 0 = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply QuadraticAlgebra.ext <;> simp [hermitianMatrix]

@[simp] theorem hermitianMatrix_add (v w : HermitianCoordinates) :
    hermitianMatrix (v + w) = hermitianMatrix v + hermitianMatrix w := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply QuadraticAlgebra.ext <;> simp [hermitianMatrix] <;> ring

theorem hermitianMatrix_isHermitian (v : HermitianCoordinates) :
    (hermitianMatrix v).conjTranspose = hermitianMatrix v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply QuadraticAlgebra.ext <;> simp [hermitianMatrix] <;> ring

private theorem eq_intCast_re_of_star_eq
    (z : E) (hz : star z = z) : (z.re : E) = z := by
  have him : z.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hz
    simp only [QuadraticAlgebra.im_star] at h
    omega
  apply QuadraticAlgebra.ext
  · simp
  · simpa [him]

/-- Every Hermitian matrix is recovered from the four coordinates above. -/
theorem hermitianMatrix_coordinates_of_isHermitian
    (H : Matrix (Fin 2) (Fin 2) E)
    (hH : H.conjTranspose = H) :
    hermitianMatrix (hermitianCoordinates H) = H := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact eq_intCast_re_of_star_eq (H 0 0)
      (congrFun (congrFun hH 0) 0)
  · apply QuadraticAlgebra.ext <;>
      simp [hermitianMatrix, hermitianCoordinates]
  · simpa [hermitianMatrix, hermitianCoordinates] using
      congrFun (congrFun hH 1) 0
  · exact eq_intCast_re_of_star_eq (H 1 1)
      (congrFun (congrFun hH 1) 1)

/-- The coordinate action induced by `H ↦ A H Aᴴ`. -/
def hermitianAction (A : Matrix (Fin 2) (Fin 2) E)
    (v : HermitianCoordinates) : HermitianCoordinates :=
  hermitianCoordinates (A * hermitianMatrix v * A.conjTranspose)

theorem hermitianAction_matrix
    (A : Matrix (Fin 2) (Fin 2) E) (v : HermitianCoordinates) :
    hermitianMatrix (hermitianAction A v) =
      A * hermitianMatrix v * A.conjTranspose := by
  apply hermitianMatrix_coordinates_of_isHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hermitianMatrix_isHermitian]
  simp only [mul_assoc]

@[simp] theorem hermitianAction_one (v : HermitianCoordinates) :
    hermitianAction (1 : Matrix (Fin 2) (Fin 2) E) v = v := by
  apply hermitianMatrix_injective
  rw [hermitianAction_matrix]
  simp

theorem hermitianAction_mul
    (A B : Matrix (Fin 2) (Fin 2) E) (v : HermitianCoordinates) :
    hermitianAction (A * B) v =
      hermitianAction A (hermitianAction B v) := by
  apply hermitianMatrix_injective
  rw [hermitianAction_matrix, hermitianAction_matrix,
    hermitianAction_matrix, Matrix.conjTranspose_mul]
  simp only [mul_assoc]

@[simp] theorem hermitianAction_zero
    (A : Matrix (Fin 2) (Fin 2) E) :
    hermitianAction A 0 = 0 := by
  apply hermitianMatrix_injective
  rw [hermitianAction_matrix, hermitianMatrix_zero]
  simp

theorem hermitianAction_add
    (A : Matrix (Fin 2) (Fin 2) E) (v w : HermitianCoordinates) :
    hermitianAction A (v + w) =
      hermitianAction A v + hermitianAction A w := by
  apply hermitianMatrix_injective
  rw [hermitianAction_matrix, hermitianMatrix_add, hermitianMatrix_add,
    hermitianAction_matrix, hermitianAction_matrix]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- An invertible Eisenstein matrix acts by an additive automorphism of the
rank-four Hermitian lattice. -/
def hermitianActionAddEquiv (A : SL2E) :
    HermitianCoordinates ≃+ HermitianCoordinates where
  toFun := hermitianAction A
  invFun := hermitianAction A⁻¹
  left_inv v := by
    rw [← hermitianAction_mul]
    simpa using hermitianAction_one v
  right_inv v := by
    rw [← hermitianAction_mul]
    simpa using hermitianAction_one v
  map_add' := hermitianAction_add A

@[simp] theorem hermitianActionAddEquiv_apply
    (A : SL2E) (v : HermitianCoordinates) :
    hermitianActionAddEquiv A v = hermitianAction A v := rfl

/-- The integral Hermitian representation of `SL₂` over the Eisenstein
integers. -/
def hermitianRepresentation :
    SL2E →* Equiv.Perm HermitianCoordinates where
  toFun A := (hermitianActionAddEquiv A).toEquiv
  map_one' := by
    apply Equiv.ext
    intro v
    exact hermitianAction_one v
  map_mul' A B := by
    apply Equiv.ext
    intro v
    exact hermitianAction_mul A B v

/-- Change coefficients from the challenge's canonical integer ring to the
explicit quadratic-algebra model. -/
def toEisensteinSL : SL3 →* SL2E :=
  Matrix.SpecialLinearGroup.map
    ringOfIntegersThreeEquivEisenstein.toRingHom

/-- The same Hermitian representation on the canonical `SL₂` model used by
the Bianchi group. -/
def bianchiHermitianRepresentation :
    SL3 →* Equiv.Perm HermitianCoordinates :=
  hermitianRepresentation.comp toEisensteinSL

@[simp] theorem bianchiHermitianRepresentation_apply
    (A : SL3) (v : HermitianCoordinates) :
    bianchiHermitianRepresentation A v =
      hermitianAction (toEisensteinSL A) v := rfl

/-- Literal matrix formula for the order-three Bianchi generator. -/
theorem bianchiHermitianRepresentation_xLift
    (v : HermitianCoordinates) :
    bianchiHermitianRepresentation xLift v =
      ![v 1,
        v 0 + v 1 + 2 * v 2 + v 3,
        -v 1 - v 2 - v 3,
        v 3] := by
  change hermitianAction (toEisensteinSL xLift) v = _
  funext i
  fin_cases i <;>
    simp [hermitianAction, hermitianCoordinates,
      hermitianMatrix, toEisensteinSL, omega, eisensteinTheta,
      Matrix.SpecialLinearGroup.map_apply_coe, xLift_coe,
      Matrix.mul_apply, QuadraticAlgebra.ext_iff] <;> ring

/-- Literal matrix formula for the first order-two Bianchi generator. -/
theorem bianchiHermitianRepresentation_yLift
    (v : HermitianCoordinates) :
    bianchiHermitianRepresentation yLift v =
      ![v 0 + v 1 + 2 * v 2 + v 3,
        v 0 + v 1 + v 2 + 2 * v 3,
        -v 1 - v 2 - v 3,
        -v 0 - v 2 - v 3] := by
  change hermitianAction (toEisensteinSL yLift) v = _
  funext i
  fin_cases i <;>
    simp [hermitianAction, hermitianCoordinates,
      hermitianMatrix, toEisensteinSL, omega, eisensteinTheta,
      Matrix.SpecialLinearGroup.map_apply_coe, yLift_coe,
      Matrix.mul_apply, QuadraticAlgebra.ext_iff] <;> ring

/-- Literal matrix formula for the second order-two Bianchi generator. -/
theorem bianchiHermitianRepresentation_zLift
    (v : HermitianCoordinates) :
    bianchiHermitianRepresentation zLift v =
      ![v 0 + v 1 + 2 * v 2 + v 3,
        v 0 + v 1 + v 2 - v 3,
        -v 0 - v 1 - 2 * v 2,
        v 0 + v 2] := by
  change hermitianAction (toEisensteinSL zLift) v = _
  funext i
  fin_cases i <;>
    simp [hermitianAction, hermitianCoordinates,
      hermitianMatrix, toEisensteinSL, omega, eisensteinTheta,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      Matrix.SpecialLinearGroup.map_apply_coe, zLift_coe,
      Matrix.mul_apply, QuadraticAlgebra.ext_iff] <;> ring

end

end Submission.EisensteinHermitianAction
