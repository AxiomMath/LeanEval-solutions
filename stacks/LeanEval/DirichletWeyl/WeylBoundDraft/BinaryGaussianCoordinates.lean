module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BinaryGaussianCoordinates
open UpperHalfPlane MeasureTheory
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 2)

def linear (z : ℍ) : (Fin 2→ℝ)≃ₗ[ℝ](Fin 2→ℝ) where
  toFun v := ![(v 0+z.re*v 1)/Real.sqrt z.im,Real.sqrt z.im*v 1]
  invFun v := ![Real.sqrt z.im*v 0-z.re*v 1/Real.sqrt z.im,v 1/Real.sqrt z.im]
  left_inv v := by
    have hy : Real.sqrt z.im≠0 := (Real.sqrt_pos.mpr z.im_pos).ne'
    funext i
    fin_cases i <;> (simp; field_simp <;> ring)
  right_inv v := by
    have hy : Real.sqrt z.im≠0 := (Real.sqrt_pos.mpr z.im_pos).ne'
    funext i
    fin_cases i <;> (simp; field_simp <;> ring)
  map_add' v w := by funext i;fin_cases i <;> (simp; ring)
  map_smul' a v := by funext i;fin_cases i <;> (simp; ring)

lemma linear_matrix (z : ℍ) : LinearMap.toMatrix' (linear z).toLinearMap=
    !![(Real.sqrt z.im)⁻¹,z.re/Real.sqrt z.im;0,Real.sqrt z.im] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply,linear]

lemma linear_det (z : ℍ) : LinearMap.det (linear z).toLinearMap=1 := by
  rw [←LinearMap.det_toMatrix',linear_matrix,Matrix.det_fin_two]
  simp [(Real.sqrt_pos.mpr z.im_pos).ne']

lemma linear_preserving (z : ℍ) : MeasurePreserving (linear z) := by
  refine ⟨(linear z).toContinuousLinearEquiv.continuous.measurable,?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 2→ℝ))
    (f:=(linear z).toLinearMap) (by rw [linear_det];norm_num)
  simpa only [LinearEquiv.coe_coe,linear_det,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using h

/-- Determinant-one coordinates of the actual binary cusp quadratic form. -/
def coordinates (z : ℍ) : Space≃L[ℝ]Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).trans
    ((linear z).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).symm)

lemma coordinates_apply (z : ℍ) (v : Space) :
    coordinates z v=WithLp.toLp 2 ![(v 0+z.re*v 1)/Real.sqrt z.im,Real.sqrt z.im*v 1] := rfl

lemma coordinates_preserving (z : ℍ) : MeasurePreserving (coordinates z) :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp ((linear_preserving z).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)))

/-- Actual inverse-transpose frequencies, without suppressing a rotation. -/
def dual (z : ℍ) (w : Space) : Space :=
  WithLp.toLp 2 ![Real.sqrt z.im*w 0,(w 1-z.re*w 0)/Real.sqrt z.im]

lemma inner_dual (z : ℍ) (v w : Space) : ⟪coordinates z v,dual z w⟫=⟪v,w⟫ := by
  have hy : Real.sqrt z.im≠0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  simp only [coordinates_apply,dual,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply]
  simp
  field_simp
  ring

/-- The exact binary form |d+c*z|²/Im(z), in standard integer-coordinate order (d,c). -/
def quadratic (z : ℍ) (v : Space) : ℝ := (v 0+z.re*v 1)^2/z.im+z.im*(v 1)^2

lemma norm_coordinates (z : ℍ) (v : Space) : ‖coordinates z v‖^2=quadratic z v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [coordinates_apply,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [div_pow,mul_pow,Real.sq_sqrt z.im_pos.le]
  rfl

lemma norm_dual (z : ℍ) (w : Space) :
    ‖dual z w‖^2=quadratic z (WithLp.toLp 2 ![w 1,-w 0]) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dual,quadratic,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,Real.sq_sqrt z.im_pos.le]
  ring

end DirichletWeylBound.BinaryGaussianCoordinates
