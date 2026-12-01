module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryCalculus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseStationaryJacobian
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryMap TriplePhaseStationaryCalculus

def matrixMap (M : Matrix (Fin 3) (Fin 3) ℝ) : Vector →L[ℝ] Vector :=
  DyadicFourierRescale.coordinates.symm.toContinuousLinearMap.comp
    ((Matrix.toLin' M).toContinuousLinearMap.comp DyadicFourierRescale.coordinates.toContinuousLinearMap)

lemma matrixMap_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vector) (i : Fin 3) :
    matrixMap M v i=∑ j, M i j*v j := by
  simp [matrixMap,DyadicFourierRescale.coordinates,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]

lemma det_matrixMap (M : Matrix (Fin 3) (Fin 3) ℝ) : (matrixMap M).det=M.det := by
  have h := LinearMap.det_conj (Matrix.toLin' M) DyadicFourierRescale.coordinates.symm.toLinearEquiv
  change (matrixMap M).det=(Matrix.toLin' M).det at h
  rw [h,← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']

/-- The matrix of the actual derivative of the inverse quadratic chart. -/
def inverseMatrix (a : Fin 3 → ℝ) (z : Vector) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := Real.sqrt (a 0)
  let r := root0 a z
  let P := Real.sqrt (side1 a z*side2 a z)
  !![2*r/b,r*(b*side2 a z+side1 a z*b)/(P*a 0),r*(b*side2 a z-side1 a z*b)/(P*a 0);
    0,b,b;0,b,-b]

lemma det_inverseMatrix {a : Fin 3 → ℝ} (ha : 0<a 0) (z : Vector) :
    (inverseMatrix a z).det= -4*Real.sqrt (a 0)*root0 a z := by
  simp [inverseMatrix,Matrix.det_fin_three]
  field_simp [(Real.sqrt_pos.mpr ha).ne']
  ring

lemma hasFDerivAt_inverse {a : Fin 3 → ℝ} {z : Vector} (hz : z ∈ target a) :
    HasFDerivAt (inverse a) (matrixMap (inverseMatrix a z)) z := by
  let p (i : Fin 3) : Vector →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  let b := Real.sqrt (a 0)
  let d1 := b • (p 1+p 2)
  let d2 := b • (p 1-p 2)
  have h1 : HasFDerivAt (side1 a) d1 z := ((p 1).hasFDerivAt.add (p 2).hasFDerivAt).const_mul b |>.const_add _
  have h2 : HasFDerivAt (side2 a) d2 z := ((p 1).hasFDerivAt.sub (p 2).hasFDerivAt).const_mul b |>.const_add _
  let dr := (a 0)⁻¹ • ((1/(2*Real.sqrt (side1 a z*side2 a z))) •
    (side1 a z • d2+side2 a z • d1)) + b⁻¹ • p 0
  have hr : HasFDerivAt (root0 a) dr z := by
    have h := ((p 0).hasFDerivAt.mul_const b⁻¹).add (((h1.mul h2).sqrt (mul_pos hz.1 hz.2.1).ne').mul_const (a 0)⁻¹)
    have e : root0 a = ((fun y => (p 0) y * b⁻¹) + fun y => Real.sqrt ((side1 a * side2 a) y) * (a 0)⁻¹) := by
      funext v
      simp [root0,div_eq_mul_inv,p,b]
    rw [e]
    refine h.congr_fderiv ?_
    ext v
    simp [dr]
    ring
  let ds : Fin 3 → Vector →L[ℝ] ℝ := ![(2*root0 a z) • dr,d1,d2]
  have hp : HasFDerivAt (fun v : Vector => ![(root0 a v)^2,side1 a v,side2 a v])
      (ContinuousLinearMap.pi ds) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [ds] using hr.pow 2
    · exact h1
    · exact h2
  have h := DyadicFourierRescale.coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp z hp
  refine (show HasFDerivAt (inverse a) _ z from h).congr_fderiv ?_
  · ext v i
    rw [matrixMap_apply]
    fin_cases i <;> simp [inverseMatrix,ds,dr,d1,d2,p,b,DyadicFourierRescale.coordinates,Fin.sum_univ_three]
    all_goals ring

/-- The true absolute Jacobian factor is positive on the exact image domain. -/
def jacobian (a : Fin 3 → ℝ) (z : Vector) : ℝ := 4*Real.sqrt (a 0)*root0 a z

lemma jacobian_pos {a : Fin 3 → ℝ} (ha : 0<a 0) {z : Vector} (hz : z ∈ target a) :
    0<jacobian a z := by unfold jacobian;exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha)) hz.2.2

lemma abs_det_inverse {a : Fin 3 → ℝ} (ha : 0<a 0) {z : Vector} (hz : z ∈ target a) :
    |(matrixMap (inverseMatrix a z)).det|=jacobian a z := by
  rw [det_matrixMap,det_inverseMatrix ha]
  rw [show -4*Real.sqrt (a 0)*root0 a z= -jacobian a z by unfold jacobian;ring,
    abs_neg,abs_of_pos (jacobian_pos ha hz)]

/-- The exact positive-domain change of variables, including its genuine derivative determinant. -/
theorem integral_normal_form {a : Fin 3 → ℝ} (ha : 0<a 0) (f : Vector → ℂ) :
    (∫ x in positive, f x)=∫ z in target a, (jacobian a z : ℂ)*f (inverse a z) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (isOpen_target a).measurableSet
    (fun z hz => (hasFDerivAt_inverse hz).hasFDerivWithinAt) (inverse_injOn ha) f
  rw [inverse_image ha] at h
  rw [h]
  apply setIntegral_congr_fun (isOpen_target a).measurableSet
  intro z hz
  dsimp only
  rw [abs_det_inverse ha hz,Complex.real_smul]

end DirichletWeylBound.TriplePhaseStationaryJacobian
