module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.EisensteinHermitianAction

@[expose] public section

/-!
# An integral intertwiner for the Eisenstein and Tits actions

The literal unimodular matrix in this file identifies the integral
Hermitian action of the three Bianchi generators with the corresponding
even Tits matrices for the tetrahedral Coxeter system.
-/

namespace Submission.EisensteinTitsIntertwiner

open Matrix
open Submission.BianchiPresentationGenerators
open Submission.EisensteinHermitianAction

abbrev Coordinates := Fin 4 → ℤ
abbrev IntegralMatrix := Matrix (Fin 4) (Fin 4) ℤ

def hermitianX : IntegralMatrix :=
  ![![0, 1, 0, 0],
    ![1, 1, 2, 1],
    ![0, -1, -1, -1],
    ![0, 0, 0, 1]]

def hermitianY : IntegralMatrix :=
  ![![1, 1, 2, 1],
    ![1, 1, 1, 2],
    ![0, -1, -1, -1],
    ![-1, 0, -1, -1]]

def hermitianZ : IntegralMatrix :=
  ![![1, 1, 2, 1],
    ![1, 1, 1, -1],
    ![-1, -1, -2, 0],
    ![1, 0, 1, 0]]

/-- The even Tits matrix corresponding to the Bianchi generator `x`. -/
def titsX : IntegralMatrix :=
  ![![0, 1, 1, -1],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![1, 1, 1, -1]]

/-- The even Tits matrix corresponding to the Bianchi generator `y`. -/
def titsY : IntegralMatrix :=
  ![![-1, 0, 0, 1],
    ![0, -1, 1, 1],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- The even Tits matrix corresponding to the Bianchi generator `z`. -/
def titsZ : IntegralMatrix :=
  ![![-1, 0, 0, 1],
    ![0, 1, 0, 0],
    ![0, 1, -1, 1],
    ![0, 0, 0, 1]]

/-- The integral change of coordinates between the two actions. -/
def intertwiner : IntegralMatrix :=
  ![![1, 0, 0, 0],
    ![0, 1, 1, -1],
    ![-1, 0, -1, 1],
    ![0, -1, 1, 0]]

/-- The inverse change of coordinates, also integral. -/
def intertwinerInv : IntegralMatrix :=
  ![![1, 0, 0, 0],
    ![1, 1, 1, 0],
    ![1, 1, 1, 1],
    ![2, 1, 2, 1]]

theorem bianchi_x_eq_hermitianX_mulVec (v : Coordinates) :
    bianchiHermitianRepresentation xLift v = hermitianX *ᵥ v := by
  rw [bianchiHermitianRepresentation_xLift]
  funext i
  fin_cases i <;>
    simp [hermitianX, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem bianchi_y_eq_hermitianY_mulVec (v : Coordinates) :
    bianchiHermitianRepresentation yLift v = hermitianY *ᵥ v := by
  rw [bianchiHermitianRepresentation_yLift]
  funext i
  fin_cases i <;>
    simp [hermitianY, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem bianchi_z_eq_hermitianZ_mulVec (v : Coordinates) :
    bianchiHermitianRepresentation zLift v = hermitianZ *ᵥ v := by
  rw [bianchiHermitianRepresentation_zLift]
  funext i
  fin_cases i <;>
    simp [hermitianZ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem hermitianX_intertwines :
    hermitianX * intertwiner = intertwiner * titsX := by
  decide

theorem hermitianY_intertwines :
    hermitianY * intertwiner = intertwiner * titsY := by
  decide

theorem hermitianZ_intertwines :
    hermitianZ * intertwiner = intertwiner * titsZ := by
  decide

@[simp] theorem intertwiner_mul_inv :
    intertwiner * intertwinerInv = 1 := by
  decide

@[simp] theorem inv_mul_intertwiner :
    intertwinerInv * intertwiner = 1 := by
  decide

theorem intertwiner_det : intertwiner.det = -1 := by
  decide

theorem intertwiner_mulVec_injective :
    Function.Injective (fun v : Coordinates => intertwiner *ᵥ v) := by
  intro v w h
  have h' := congrArg (fun u => intertwinerInv *ᵥ u) h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    inv_mul_intertwiner] at h'
  simpa using h'

theorem intertwiner_mulVec_surjective :
    Function.Surjective (fun v : Coordinates => intertwiner *ᵥ v) := by
  intro v
  refine ⟨intertwinerInv *ᵥ v, ?_⟩
  change intertwiner *ᵥ (intertwinerInv *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, intertwiner_mul_inv]
  simp

end Submission.EisensteinTitsIntertwiner
