module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryGeneralLinearAction
open Matrix TernaryTraceZero
open scoped MatrixGroups
variable {R : Type*} [CommRing R]

/-- Literal conjugation coordinates for every general linear matrix, including noncompact ones. -/
def action (g : GL (Fin 2) R) (v : Fin 3→R) : Fin 3→R :=
  let A := g.val*matrix v*(g⁻¹).val
  ![A 0 0,A 0 1,A 1 0]

lemma matrix_action (g : GL (Fin 2) R) (v : Fin 3→R) :
    matrix (action g v)=g.val*matrix v*(g⁻¹).val := by
  let A := g.val*matrix v*(g⁻¹).val
  have ht : A 0 0+A 1 1=0 := by
    have h := Matrix.trace_units_conj g (matrix v)
    simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_two,TernaryTraceZero.matrix,A] using h
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · change -(A 0 0)=A 1 1
    exact neg_eq_of_add_eq_zero_left (by simpa only [add_comm] using ht)

lemma action_one (v : Fin 3→R) : action (1 : GL (Fin 2) R) v=v := by
  apply matrix_injective
  simp only [matrix_action,inv_one,Units.val_one,one_mul,mul_one]

lemma action_mul (g h : GL (Fin 2) R) (v : Fin 3→R) : action (g*h) v=action g (action h v) := by
  apply matrix_injective
  simp only [matrix_action,_root_.mul_inv_rev,Units.val_mul,Matrix.mul_assoc]

lemma matrix_add (v w : Fin 3→R) : matrix (v+w)=matrix v+matrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,add_comm]

lemma action_add (g : GL (Fin 2) R) (v w : Fin 3→R) : action g (v+w)=action g v+action g w := by
  apply matrix_injective
  simp only [matrix_action,matrix_add,Matrix.mul_add,Matrix.add_mul]

lemma matrix_smul (r : R) (v : Fin 3→R) : matrix (r • v)=r • matrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

lemma action_smul (g : GL (Fin 2) R) (r : R) (v : Fin 3→R) : action g (r • v)=r • action g v := by
  apply matrix_injective
  simp only [matrix_action,matrix_smul,Matrix.mul_smul,Matrix.smul_mul]

/-- Genuine linear automorphism of the ternary space for every GL₂ element. -/
def linearEquiv (g : GL (Fin 2) R) : (Fin 3→R) ≃ₗ[R] (Fin 3→R) where
  toFun := action g
  invFun := action g⁻¹
  left_inv v := by rw [←action_mul,inv_mul_cancel,action_one]
  right_inv v := by rw [←action_mul,mul_inv_cancel,action_one]
  map_add' := action_add g
  map_smul' := action_smul g

lemma quadratic_action (g : GL (Fin 2) R) (v : Fin 3→R) : quadratic (action g v)=quadratic v := by
  rw [quadratic_det,matrix_action,Matrix.det_mul,Matrix.det_mul]
  have hd : Matrix.det g.val*Matrix.det (g⁻¹).val=1 := by
    rw [←Matrix.det_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.det_one]
  rw [mul_right_comm,hd,one_mul,quadratic_det]

lemma scalar_action (u : Rˣ) (v : Fin 3→R) : action (GeneralLinearGroup.scalar (Fin 2) u) v=v := by
  apply matrix_injective
  rw [matrix_action]
  have hc : (GeneralLinearGroup.scalar (Fin 2) u).val*matrix v=
      matrix v*(GeneralLinearGroup.scalar (Fin 2) u).val :=
    Matrix.scalar_comm _ (Commute.all _) _
  rw [hc,Matrix.mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

/-- The actual whole-group conjugation representation as an endomorphism homomorphism. -/
def actionHom : GL (Fin 2) R →* Function.End (Fin 3→R) where
  toFun := action
  map_one' := funext action_one
  map_mul' g h := funext (action_mul g h)

lemma kills_scalars : (actionHom (R:=R)).comp (GeneralLinearGroup.scalar (Fin 2))=1 := by
  ext u
  funext v
  exact scalar_action u v

/-- The same actual conjugation representation descends to the full projective group. -/
def projective : PGL(2,R) →* Function.End (Fin 3→R) := ProjGenLinGroup.lift actionHom kills_scalars

lemma projective_mk (g : GL (Fin 2) R) (v : Fin 3→R) : projective (ProjGenLinGroup.mk g) v=action g v := rfl

lemma projective_one (v : Fin 3→R) : projective (1 : PGL(2,R)) v=v := by
  rw [map_one]
  rfl

lemma projective_mul (g h : PGL(2,R)) (v : Fin 3→R) : projective (g*h) v=projective g (projective h v) := by
  rw [map_mul]
  rfl

end DirichletWeylBound.TernaryGeneralLinearAction
