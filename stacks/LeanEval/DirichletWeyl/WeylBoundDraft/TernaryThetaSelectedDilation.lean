module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaSelectedDilation
open UpperHalfPlane Matrix TernaryTraceZero TernaryThetaOddSchwartz
open TernaryThetaCoordinates TernaryThetaPartialDerivatives TernaryThetaMajorant

/-- The literal half-scale source point, internal to the refined vector kernel. -/
def halfSource (z : ℍ) : ℍ := ⟨(z:ℂ)/2,by simpa using half_pos z.im_pos⟩

@[simp] lemma halfSource_re (z : ℍ) : (halfSource z).re=z.re/2 := by simp [halfSource]
@[simp] lemma halfSource_im (z : ℍ) : (halfSource z).im=z.im/2 := by simp [halfSource]

/-- Determinant-one dilation of the real tracezero coordinates. -/
def dilateVector (w : Fin 3→ℝ) : Fin 3→ℝ := ![w 0,2*w 1,w 2/2]

lemma quadratic_dilate (w : Fin 3→ℝ) : quadratic (dilateVector w)=quadratic w := by
  simp [quadratic,dilateVector]
  ring

lemma negative_dilate (z : ℍ) (w : Fin 3→ℝ) :
    negative z (dilateVector w)=negative (halfSource z) w := by
  simp only [negative_formula,halfSource_re,halfSource_im,dilateVector,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  field_simp

lemma majorant_dilate (z : ℍ) (w : Fin 3→ℝ) :
    majorant z (dilateVector w)=majorant (halfSource z) w := by
  simp only [majorant_coordinates,halfSource_re,halfSource_im,dilateVector,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  field_simp

lemma scalarTerm_dilate (z : ℍ) (u v : ℝ) (w : Fin 3→ℝ) :
    scalarTerm z u v (dilateVector w)=scalarTerm (halfSource z) u v w := by
  simp only [scalarTerm,uFactor,vFactor,quadratic_dilate,majorant_dilate]

lemma gaussian_dilate (z τ : ℍ) (w : Fin 3→ℝ) :
    TernaryThetaSchwartz.gaussian z τ (dilateVector w)=
      TernaryThetaSchwartz.gaussian (halfSource z) τ w := by
  simp only [TernaryThetaSchwartz.gaussian_apply,scalarTerm_dilate]

lemma test_dilate (z τ : ℍ) (w : Fin 3→ℝ) :
    test z τ (dilateVector w)=test (halfSource z) τ w := by
  simp only [test_apply,negative_dilate,scalarTerm_dilate]

end DirichletWeylBound.TernaryThetaSelectedDilation
