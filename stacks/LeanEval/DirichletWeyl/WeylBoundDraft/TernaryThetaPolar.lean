module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaPolar
open Matrix TernaryTraceZero
variable {R : Type*} [CommRing R]

/-- The actual polarization of -det on tracezero matrices. -/
def polar (v w : Fin 3→R) : R := 2*v 0*w 0+v 1*w 2+v 2*w 1

lemma polarization (v w : Fin 3→R) : quadratic (v+w)-quadratic v-quadratic w=polar v w := by
  simp [quadratic,polar]
  ring

lemma polar_symm (v w : Fin 3→R) : polar v w=polar w v := by unfold polar;ring

lemma polar_add_left (u v w : Fin 3→R) : polar (u+v) w=polar u w+polar v w := by
  simp [polar];ring

lemma polar_smul_left (a : R) (v w : Fin 3→R) : polar (a • v) w=a*polar v w := by
  simp [polar];ring

/-- Normalized integral coordinates mapped to the actual level lattice. -/
def embed (N : R) (v : Fin 3→R) : Fin 3→R := ![v 0,v 1,N*v 2]

lemma matrix_embed (N : R) (v : Fin 3→R) : matrix (embed N v)=!![v 0,v 1;N*v 2,-v 0] := rfl

lemma quadratic_embed (N : R) (v : Fin 3→R) : quadratic (embed N v)=v 0^2+N*v 1*v 2 := by
  simp [quadratic,embed];ring

def gram (N : R) : Matrix (Fin 3) (Fin 3) R := !![2,0,0;0,0,N;0,N,0]

lemma polar_embed (N : R) (v w : Fin 3→R) :
    polar (embed N v) (embed N w)=2*v 0*w 0+N*(v 1*w 2+v 2*w 1) := by
  simp [polar,embed];ring

lemma gram_pairing (N : R) (v w : Fin 3→R) :
    (gram N).toBilin' v w=polar (embed N v) (embed N w) := by
  simp [Matrix.toBilin'_apply,gram,polar,embed,Fin.sum_univ_succ]
  ring

lemma gram_det (N : R) : (gram N).det= -2*N^2 := by
  simp [gram,Matrix.det_fin_three]
  ring

lemma gram_det_ne_zero {N : ℚ} (hN : N≠0) : (gram N).det≠0 := by
  rw [gram_det]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hN)

end DirichletWeylBound.TernaryThetaPolar
