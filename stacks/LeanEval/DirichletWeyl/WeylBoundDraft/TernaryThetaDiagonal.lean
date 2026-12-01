module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPolar

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaDiagonal
open UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaCoordinates TernaryThetaPolar

/-- The actual majorant's positive-positive-negative coordinates. -/
def diagonal (z : ℍ) (w : Fin 3→ℝ) : Fin 3→ℝ :=
  ![w 0-z.re*w 2,
    ((w 1+2*z.re*w 0-z.re^2*w 2)/z.im+z.im*w 2)/2,
    ((w 1+2*z.re*w 0-z.re^2*w 2)/z.im-z.im*w 2)/2]

def undiagonal (z : ℍ) (s : Fin 3→ℝ) : Fin 3→ℝ :=
  ![s 0+z.re*(s 1-s 2)/z.im,
    z.im*(s 1+s 2)-2*z.re*s 0-z.re^2*(s 1-s 2)/z.im,
    (s 1-s 2)/z.im]

lemma diagonal_undiagonal (z : ℍ) (s : Fin 3→ℝ) : diagonal z (undiagonal z s)=s := by
  have hy := z.im_pos.ne'
  funext i
  fin_cases i <;> simp [diagonal,undiagonal] <;> field_simp <;> ring

lemma undiagonal_diagonal (z : ℍ) (w : Fin 3→ℝ) : undiagonal z (diagonal z w)=w := by
  have hy := z.im_pos.ne'
  funext i
  fin_cases i <;> simp [diagonal,undiagonal] <;> field_simp <;> ring

/-- Coordinate synthesis, as an actual linear equivalence of the ambient real space. -/
def coordinates (z : ℍ) : (Fin 3→ℝ) ≃ₗ[ℝ] (Fin 3→ℝ) where
  toFun := undiagonal z
  invFun := diagonal z
  left_inv := diagonal_undiagonal z
  right_inv := undiagonal_diagonal z
  map_add' s t := by funext i;fin_cases i <;> simp [undiagonal] <;> ring
  map_smul' c s := by funext i;fin_cases i <;> simp [undiagonal] <;> ring

lemma coordinates_apply (z : ℍ) (s : Fin 3→ℝ) : coordinates z s=undiagonal z s := rfl
lemma coordinates_symm_apply (z : ℍ) (w : Fin 3→ℝ) : (coordinates z).symm w=diagonal z w := rfl

lemma majorant_diagonal (z : ℍ) (w : Fin 3→ℝ) :
    majorant z w=(diagonal z w 0)^2+(diagonal z w 1)^2+(diagonal z w 2)^2 := by
  rw [majorant_coordinates]
  simp [diagonal]
  ring

lemma quadratic_diagonal (z : ℍ) (w : Fin 3→ℝ) :
    quadratic w=(diagonal z w 0)^2+(diagonal z w 1)^2-(diagonal z w 2)^2 := by
  have hy := z.im_pos.ne'
  simp [quadratic,diagonal]
  field_simp
  ring

lemma polar_diagonal (z : ℍ) (w t : Fin 3→ℝ) :
    polar w t=2*(diagonal z w 0*diagonal z t 0+diagonal z w 1*diagonal z t 1-
      diagonal z w 2*diagonal z t 2) := by
  have hy := z.im_pos.ne'
  simp [polar,diagonal]
  field_simp
  ring

lemma majorant_coordinates_apply (z : ℍ) (s : Fin 3→ℝ) :
    majorant z (coordinates z s)=s 0^2+s 1^2+s 2^2 := by
  rw [majorant_diagonal,coordinates_apply,diagonal_undiagonal]

lemma quadratic_coordinates_apply (z : ℍ) (s : Fin 3→ℝ) :
    quadratic (coordinates z s)=s 0^2+s 1^2-s 2^2 := by
  rw [quadratic_diagonal,coordinates_apply,diagonal_undiagonal]

lemma polar_coordinates_apply (z : ℍ) (s t : Fin 3→ℝ) :
    polar (coordinates z s) t=2*(s 0*diagonal z t 0+s 1*diagonal z t 1-s 2*diagonal z t 2) := by
  rw [polar_diagonal,coordinates_apply,diagonal_undiagonal]

lemma coordinates_matrix (z : ℍ) : LinearMap.toMatrix' (coordinates z).toLinearMap=
    !![1,z.re/z.im,-z.re/z.im;
      -2*z.re,z.im-z.re^2/z.im,z.im+z.re^2/z.im;
      0,1/z.im,-1/z.im] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply,coordinates,undiagonal]
  ring

/-- The actual Jacobian is -2, independently of z. -/
lemma coordinates_det (z : ℍ) : LinearMap.det (coordinates z).toLinearMap= -2 := by
  rw [←LinearMap.det_toMatrix',coordinates_matrix]
  simp [Matrix.det_fin_three]
  have hy := z.im_pos.ne'
  field_simp
  ring

end DirichletWeylBound.TernaryThetaDiagonal
