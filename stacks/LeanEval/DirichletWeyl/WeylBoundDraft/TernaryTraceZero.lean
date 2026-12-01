module
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryTraceZero
open Matrix
open scoped MatrixGroups
variable {R : Type*} [CommRing R]

/-- Coordinates of an actual trace-zero matrix. -/
def matrix (v : Fin 3→R) : Matrix (Fin 2) (Fin 2) R := !![v 0,v 1;v 2,-v 0]

def quadratic (v : Fin 3→R) : R := v 0^2+v 1*v 2

lemma quadratic_det (v : Fin 3→R) : quadratic v= -(matrix v).det := by
  simp only [quadratic,matrix,Matrix.det_fin_two_of]
  ring

lemma matrix_injective : Function.Injective (matrix (R:=R)) := by
  intro v w h
  have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 0) h
  have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 1) h
  have h2 := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 1 0) h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Polynomial coordinates of literal matrix conjugation. -/
def conjugate (g : SL(2,R)) (v : Fin 3→R) : Fin 3→R :=
  ![(g 0 0*g 1 1+g 0 1*g 1 0)*v 0+g 0 1*g 1 1*v 2-g 0 0*g 1 0*v 1,
    g 0 0^2*v 1-2*g 0 0*g 0 1*v 0-g 0 1^2*v 2,
    g 1 1^2*v 2+2*g 1 0*g 1 1*v 0-g 1 0^2*v 1]

lemma matrix_conjugate (g : SL(2,R)) (v : Fin 3→R) :
    matrix (conjugate g v)=(g : Matrix (Fin 2) (Fin 2) R)*matrix v*(g⁻¹ : SL(2,R)) := by
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,conjugate,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma conjugate_one (v : Fin 3→R) : conjugate (1 : SL(2,R)) v=v := by
  apply matrix_injective
  simp only [matrix_conjugate,Matrix.SpecialLinearGroup.coe_one,inv_one,one_mul,mul_one]

lemma conjugate_mul (g h : SL(2,R)) (v : Fin 3→R) :
    conjugate (g*h) v=conjugate g (conjugate h v) := by
  apply matrix_injective
  simp only [matrix_conjugate,Matrix.SpecialLinearGroup.coe_mul,_root_.mul_inv_rev,Matrix.mul_assoc]

lemma quadratic_conjugate (g : SL(2,R)) (v : Fin 3→R) : quadratic (conjugate g v)=quadratic v := by
  rw [quadratic_det,matrix_conjugate,Matrix.det_mul,Matrix.det_mul]
  simp only [Matrix.SpecialLinearGroup.det_coe,one_mul,mul_one,quadratic_det]

end DirichletWeylBound.TernaryTraceZero
