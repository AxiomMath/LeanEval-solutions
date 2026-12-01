module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPrimeRealScaling

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ThetaSourceAffineTests
open UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaPartialDerivatives
open TernaryThetaSchwartz TernaryThetaOddSchwartz ThetaPrimeRealScaling

/-- Physical inverse-conjugation by the positive diagonal source matrix. -/
def dilation (a : ℝ) (w : Fin 3→ℝ) : Fin 3→ℝ := ![w 0,w 1/a,a*w 2]

/-- Physical inverse-conjugation by the upper-unipotent source matrix. -/
def translation (b : ℝ) (w : Fin 3→ℝ) : Fin 3→ℝ :=
  ![w 0-b*w 2,w 1+2*b*w 0-b^2*w 2,w 2]

lemma quadratic_dilation (a : ℝ) (ha : 0<a) (w : Fin 3→ℝ) : quadratic (dilation a w)=quadratic w := by
  simp [quadratic,dilation]
  field_simp

lemma negative_dilation (a : ℝ) (ha : 0<a) (z : ℍ) (w : Fin 3→ℝ) :
    negative (point a ha 0 z) w=negative z (dilation a w) := by
  simp only [negative_formula,point_re,point_im,add_zero,dilation,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  field_simp

lemma majorant_dilation (a : ℝ) (ha : 0<a) (z : ℍ) (w : Fin 3→ℝ) :
    majorant (point a ha 0 z) w=majorant z (dilation a w) := by
  simp only [TernaryThetaCoordinates.majorant_coordinates,point_re,point_im,add_zero,dilation,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  field_simp

lemma gaussian_dilation (a : ℝ) (ha : 0<a) (z τ : ℍ) (w : Fin 3→ℝ) :
    gaussian (point a ha 0 z) τ w=gaussian z τ (dilation a w) := by
  simp only [gaussian_apply,scalarTerm,uFactor,vFactor,quadratic_dilation a ha,majorant_dilation]

lemma test_dilation (a : ℝ) (ha : 0<a) (z τ : ℍ) (w : Fin 3→ℝ) :
    test (point a ha 0 z) τ w=test z τ (dilation a w) := by
  simp only [test_apply,scalarTerm,uFactor,vFactor,quadratic_dilation a ha,majorant_dilation,negative_dilation]

lemma quadratic_translation (b : ℝ) (w : Fin 3→ℝ) : quadratic (translation b w)=quadratic w := by
  simp [quadratic,translation]
  ring

lemma negative_translation (b : ℝ) (z : ℍ) (w : Fin 3→ℝ) :
    negative (point 1 zero_lt_one b z) w=negative z (translation b w) := by
  simp only [negative_formula,point_re,point_im,one_mul,translation,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring

lemma majorant_translation (b : ℝ) (z : ℍ) (w : Fin 3→ℝ) :
    majorant (point 1 zero_lt_one b z) w=majorant z (translation b w) := by
  simp only [TernaryThetaCoordinates.majorant_coordinates,point_re,point_im,one_mul,translation,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring

lemma gaussian_translation (b : ℝ) (z τ : ℍ) (w : Fin 3→ℝ) :
    gaussian (point 1 zero_lt_one b z) τ w=gaussian z τ (translation b w) := by
  simp only [gaussian_apply,scalarTerm,uFactor,vFactor,quadratic_translation,majorant_translation]

lemma test_translation (b : ℝ) (z τ : ℍ) (w : Fin 3→ℝ) :
    test (point 1 zero_lt_one b z) τ w=test z τ (translation b w) := by
  simp only [test_apply,scalarTerm,uFactor,vFactor,quadratic_translation,majorant_translation,negative_translation]

end DirichletWeylBound.ThetaSourceAffineTests
