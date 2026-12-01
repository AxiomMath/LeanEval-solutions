module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.EisensteinTitsIntertwiner
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterHolonomyBianchiWords

@[expose] public section

/-!
# Tits matrices for the sister fibre generators

This file records the literal integral matrices of the two free-fibre
generators in the even Tits representation.  It also connects them, through
the unimodular Eisenstein--Tits intertwiner, to the concrete sister holonomy.
-/

namespace Submission.Section7SisterTitsFibreMatrices

open Matrix
open Submission.BianchiPresentationGenerators
open Submission.EisensteinHermitianAction
open Submission.EisensteinTitsIntertwiner
open Submission.Section7SisterConcreteGenerators

noncomputable section

/-- The inverse of the order-three Tits generator. -/
def titsXInv : IntegralMatrix :=
  ![![-1, 0, 0, 1],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![-1, 1, 1, 0]]

/-- Tits matrix of the first free-fibre generator `C`. -/
def titsC : IntegralMatrix :=
  ![![0, 1, 1, -1],
    ![5, 6, 8, -9],
    ![5, 6, 10, -10],
    ![6, 9, 12, -13]]

/-- Inverse Tits matrix of the first free-fibre generator. -/
def titsCInv : IntegralMatrix :=
  ![![6, 4, 1, -4],
    ![10, 5, 1, -5],
    ![9, 4, 2, -5],
    ![18, 9, 3, -10]]

/-- Tits matrix of the stable letter `T`. -/
def titsT : IntegralMatrix :=
  ![![10, 9, 3, -9],
    ![13, 14, 4, -13],
    ![17, 18, 4, -16],
    ![28, 29, 8, -27]]

/-- Inverse Tits matrix of the stable letter. -/
def titsTInv : IntegralMatrix :=
  ![![4, 6, 3, -6],
    ![8, 17, 7, -15],
    ![11, 22, 8, -19],
    ![16, 31, 13, -28]]

/-- Tits matrix of the second free-fibre generator `T⁻¹ C T`. -/
def titsB : IntegralMatrix :=
  ![![32, 27, 3, -23],
    ![91, 76, 6, -63],
    ![107, 88, 8, -74],
    ![162, 135, 12, -113]]

/-- Inverse Tits matrix of the second free-fibre generator. -/
def titsBInv : IntegralMatrix :=
  ![![20, 18, 9, -20],
    ![82, 73, 33, -79],
    ![107, 94, 44, -103],
    ![138, 123, 57, -134]]

theorem titsXInv_eq_sq : titsXInv = titsX ^ 2 := by
  decide

@[simp] theorem titsX_mul_inv : titsX * titsXInv = 1 := by
  decide

@[simp] theorem titsXInv_mul_titsX : titsXInv * titsX = 1 := by
  decide

/-- The literal `C` matrix is the matrix of its Bianchi word. -/
theorem titsC_eq_word :
    titsC =
      titsXInv * titsY * titsZ * titsY * titsXInv * titsZ * titsY *
        titsX * titsZ * titsY * titsX := by
  decide

/-- The literal `T` matrix is the matrix of its Bianchi word. -/
theorem titsT_eq_word :
    titsT =
      titsXInv * titsZ * titsY * titsXInv * titsZ * titsY * titsX *
        titsZ * titsXInv * titsY * titsZ * titsX := by
  decide

theorem titsTInv_conj_titsC_titsT :
    titsTInv * titsC * titsT = titsB := by
  decide

@[simp] theorem titsC_mul_inv : titsC * titsCInv = 1 := by
  decide

@[simp] theorem titsCInv_mul_titsC : titsCInv * titsC = 1 := by
  decide

@[simp] theorem titsT_mul_inv : titsT * titsTInv = 1 := by
  decide

@[simp] theorem titsTInv_mul_titsT : titsTInv * titsT = 1 := by
  decide

@[simp] theorem titsB_mul_inv : titsB * titsBInv = 1 := by
  decide

@[simp] theorem titsBInv_mul_titsB : titsBInv * titsB = 1 := by
  decide

/-- Hermitian matrix of the concrete first fibre generator. -/
def hermitianC : IntegralMatrix :=
  ![![0, 1, 0, 0],
    ![1, 3, -3, 0],
    ![0, 1, -1, -1],
    ![0, 1, 0, 1]]

/-- Hermitian matrix of its inverse. -/
def hermitianCInv : IntegralMatrix :=
  ![![3, 1, -3, -3],
    ![1, 0, 0, 0],
    ![2, 0, -1, -1],
    ![-1, 0, 0, 1]]

/-- Hermitian matrix of the concrete stable letter. -/
def hermitianT : IntegralMatrix :=
  ![![4, 3, -6, -6],
    ![1, 1, -1, -2],
    ![0, 1, -1, -1],
    ![2, 1, -2, -3]]

/-- Hermitian matrix of the inverse stable letter. -/
def hermitianTInv : IntegralMatrix :=
  ![![1, 3, -3, -3],
    ![1, 4, -2, -4],
    ![0, 2, -1, -1],
    ![1, 2, -2, -3]]

/-- Hermitian matrix of the second free-fibre generator. -/
def hermitianB : IntegralMatrix :=
  ![![16, 7, -16, -20],
    ![19, 7, -17, -22],
    ![12, 5, -11, -15],
    ![8, 3, -8, -9]]

/-- Hermitian matrix of its inverse. -/
def hermitianBInv : IntegralMatrix :=
  ![![7, 7, -13, -11],
    ![19, 16, -32, -28],
    ![4, 4, -7, -7],
    ![9, 8, -16, -13]]

theorem hermitianC_intertwines :
    hermitianC * intertwiner = intertwiner * titsC := by
  decide

theorem hermitianCInv_intertwines :
    hermitianCInv * intertwiner = intertwiner * titsCInv := by
  decide

theorem hermitianT_intertwines :
    hermitianT * intertwiner = intertwiner * titsT := by
  decide

theorem hermitianTInv_intertwines :
    hermitianTInv * intertwiner = intertwiner * titsTInv := by
  decide

theorem hermitianB_intertwines :
    hermitianB * intertwiner = intertwiner * titsB := by
  decide

theorem hermitianBInv_intertwines :
    hermitianBInv * intertwiner = intertwiner * titsBInv := by
  decide

@[simp] theorem hermitianC_mul_inv :
    hermitianC * hermitianCInv = 1 := by
  decide

@[simp] theorem hermitianCInv_mul_hermitianC :
    hermitianCInv * hermitianC = 1 := by
  decide

@[simp] theorem hermitianT_mul_inv :
    hermitianT * hermitianTInv = 1 := by
  decide

@[simp] theorem hermitianTInv_mul_hermitianT :
    hermitianTInv * hermitianT = 1 := by
  decide

@[simp] theorem hermitianB_mul_inv :
    hermitianB * hermitianBInv = 1 := by
  decide

@[simp] theorem hermitianBInv_mul_hermitianB :
    hermitianBInv * hermitianB = 1 := by
  decide

theorem hermitianTInv_conj_hermitianC_hermitianT :
    hermitianTInv * hermitianC * hermitianT = hermitianB := by
  decide

/-- The Hermitian action of the concrete `C` lift has the displayed matrix. -/
theorem bianchiHermitianRepresentation_holonomyCLift
    (v : Coordinates) :
    bianchiHermitianRepresentation holonomyCLift v =
      hermitianC *ᵥ v := by
  change hermitianAction (toEisensteinSL holonomyCLift) v = _
  funext i
  fin_cases i <;>
    simp [hermitianAction, hermitianCoordinates, hermitianMatrix,
      hermitianC, toEisensteinSL, omega, eisensteinTheta,
      map_ofNat, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      Matrix.SpecialLinearGroup.map_apply_coe, holonomyCLift_coe,
      holonomyCMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.mul_apply, QuadraticAlgebra.ext_iff] <;> ring

/-- The Hermitian action of the concrete stable-letter lift has the
displayed matrix. -/
theorem bianchiHermitianRepresentation_holonomyTLift
    (v : Coordinates) :
    bianchiHermitianRepresentation holonomyTLift v =
      hermitianT *ᵥ v := by
  change hermitianAction (toEisensteinSL holonomyTLift) v = _
  funext i
  fin_cases i <;>
    simp [hermitianAction, hermitianCoordinates, hermitianMatrix,
      hermitianT, toEisensteinSL, omega, eisensteinTheta,
      map_ofNat, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      Matrix.SpecialLinearGroup.map_apply_coe, holonomyTLift_coe,
      holonomyTMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.mul_apply, QuadraticAlgebra.ext_iff] <;> ring

theorem bianchiHermitianRepresentation_holonomyCLift_inv
    (v : Coordinates) :
    bianchiHermitianRepresentation holonomyCLift⁻¹ v =
      hermitianCInv *ᵥ v := by
  apply (bianchiHermitianRepresentation holonomyCLift).injective
  calc
    bianchiHermitianRepresentation holonomyCLift
        (bianchiHermitianRepresentation holonomyCLift⁻¹ v) = v := by
      rw [map_inv]
      exact Equiv.apply_symm_apply _ _
    _ = bianchiHermitianRepresentation holonomyCLift
        (hermitianCInv *ᵥ v) := by
      rw [bianchiHermitianRepresentation_holonomyCLift,
        Matrix.mulVec_mulVec, hermitianC_mul_inv]
      simp

theorem bianchiHermitianRepresentation_holonomyTLift_inv
    (v : Coordinates) :
    bianchiHermitianRepresentation holonomyTLift⁻¹ v =
      hermitianTInv *ᵥ v := by
  apply (bianchiHermitianRepresentation holonomyTLift).injective
  calc
    bianchiHermitianRepresentation holonomyTLift
        (bianchiHermitianRepresentation holonomyTLift⁻¹ v) = v := by
      rw [map_inv]
      exact Equiv.apply_symm_apply _ _
    _ = bianchiHermitianRepresentation holonomyTLift
        (hermitianTInv *ᵥ v) := by
      rw [bianchiHermitianRepresentation_holonomyTLift,
        Matrix.mulVec_mulVec, hermitianT_mul_inv]
      simp

/-- Matrix formula for the eliminated second fibre generator. -/
theorem bianchiHermitianRepresentation_holonomyB
    (v : Coordinates) :
    bianchiHermitianRepresentation
        (holonomyTLift⁻¹ * holonomyCLift * holonomyTLift) v =
      hermitianB *ᵥ v := by
  rw [map_mul, map_mul]
  change bianchiHermitianRepresentation holonomyTLift⁻¹
      (bianchiHermitianRepresentation holonomyCLift
        (bianchiHermitianRepresentation holonomyTLift v)) = _
  rw [bianchiHermitianRepresentation_holonomyTLift,
    bianchiHermitianRepresentation_holonomyCLift,
    bianchiHermitianRepresentation_holonomyTLift_inv,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hermitianTInv_conj_hermitianC_hermitianT]

theorem bianchiHermitianRepresentation_holonomyB_inv
    (v : Coordinates) :
    bianchiHermitianRepresentation
        (holonomyTLift⁻¹ * holonomyCLift * holonomyTLift)⁻¹ v =
      hermitianBInv *ᵥ v := by
  let B : SL3 := holonomyTLift⁻¹ * holonomyCLift * holonomyTLift
  apply (bianchiHermitianRepresentation B).injective
  calc
    bianchiHermitianRepresentation B
        (bianchiHermitianRepresentation B⁻¹ v) = v := by
      rw [map_inv]
      exact Equiv.apply_symm_apply _ _
    _ = bianchiHermitianRepresentation B
        (hermitianBInv *ᵥ v) := by
      change v = bianchiHermitianRepresentation
        (holonomyTLift⁻¹ * holonomyCLift * holonomyTLift)
          (hermitianBInv *ᵥ v)
      rw [bianchiHermitianRepresentation_holonomyB,
        Matrix.mulVec_mulVec, hermitianB_mul_inv]
      simp

theorem holonomyCLift_intertwines_titsC (v : Coordinates) :
    bianchiHermitianRepresentation holonomyCLift (intertwiner *ᵥ v) =
      intertwiner *ᵥ (titsC *ᵥ v) := by
  rw [bianchiHermitianRepresentation_holonomyCLift,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hermitianC_intertwines]

theorem holonomyCLift_inv_intertwines_titsCInv (v : Coordinates) :
    bianchiHermitianRepresentation holonomyCLift⁻¹ (intertwiner *ᵥ v) =
      intertwiner *ᵥ (titsCInv *ᵥ v) := by
  rw [bianchiHermitianRepresentation_holonomyCLift_inv,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hermitianCInv_intertwines]

theorem holonomyTLift_intertwines_titsT (v : Coordinates) :
    bianchiHermitianRepresentation holonomyTLift (intertwiner *ᵥ v) =
      intertwiner *ᵥ (titsT *ᵥ v) := by
  rw [bianchiHermitianRepresentation_holonomyTLift,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hermitianT_intertwines]

theorem holonomyTLift_inv_intertwines_titsTInv (v : Coordinates) :
    bianchiHermitianRepresentation holonomyTLift⁻¹ (intertwiner *ᵥ v) =
      intertwiner *ᵥ (titsTInv *ᵥ v) := by
  rw [bianchiHermitianRepresentation_holonomyTLift_inv,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hermitianTInv_intertwines]

theorem holonomyBLift_intertwines_titsB (v : Coordinates) :
    bianchiHermitianRepresentation
        (holonomyTLift⁻¹ * holonomyCLift * holonomyTLift)
        (intertwiner *ᵥ v) = intertwiner *ᵥ (titsB *ᵥ v) := by
  rw [bianchiHermitianRepresentation_holonomyB,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hermitianB_intertwines]

theorem holonomyBLift_inv_intertwines_titsBInv (v : Coordinates) :
    bianchiHermitianRepresentation
        (holonomyTLift⁻¹ * holonomyCLift * holonomyTLift)⁻¹
        (intertwiner *ᵥ v) = intertwiner *ᵥ (titsBInv *ᵥ v) := by
  rw [bianchiHermitianRepresentation_holonomyB_inv,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hermitianBInv_intertwines]

/-- The central involution acts trivially on Hermitian matrices. -/
theorem bianchiHermitianRepresentation_s_sq (v : Coordinates) :
    bianchiHermitianRepresentation (s ^ 2) v = v := by
  change hermitianAction (toEisensteinSL (s ^ 2)) v = v
  funext i
  fin_cases i <;>
    simp [hermitianAction, hermitianCoordinates, hermitianMatrix,
      toEisensteinSL, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.SpecialLinearGroup.coe_pow, s_coe, pow_succ,
      Matrix.mul_apply, QuadraticAlgebra.ext_iff] <;> ring

/-- The Hermitian representation kills precisely the scalar ambiguity used
to project from `SL₂` to `PSL₂`. -/
theorem bianchiHermitianRepresentation_eq_self_of_project_eq_one
    (A : SL3) (hA : project A = 1) (v : Coordinates) :
    bianchiHermitianRepresentation A v = v := by
  have hcenter : A ∈ Subgroup.center SL3 := by
    exact (QuotientGroup.eq_one_iff A).mp (by simpa [project] using hA)
  obtain ⟨r, hr, hrscalar⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.mp hcenter
  have hr2 : r ^ 2 = 1 := by
    simpa using hr
  rcases (sq_eq_one_iff.mp hr2) with hrone | hrneg
  · have hAone : A = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have hij := congrFun (congrFun hrscalar i) j
      simpa [hrone, Matrix.scalar_apply] using hij.symm
    rw [hAone]
    simp
  · have hAs : A = s ^ 2 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have hij := congrFun (congrFun hrscalar i) j
      fin_cases i <;> fin_cases j <;>
        simpa [hrneg, Matrix.scalar_apply,
          Matrix.SpecialLinearGroup.coe_pow, s_coe, pow_succ,
          Matrix.mul_apply] using hij.symm
    rw [hAs]
    exact bianchiHermitianRepresentation_s_sq v

end

end Submission.Section7SisterTitsFibreMatrices
