module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPartialDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaRealOverlap
open UpperHalfPlane MeasureTheory TernaryThetaMajorant TernaryThetaPartialDerivatives

/-- The literal real-place Schwartz Gaussian at target i. -/
def gaussian (z : ℍ) (w : Fin 3 → ℝ) : ℝ := Real.exp (-2*Real.pi*majorant z w)

lemma scalarTerm_zero_one (z : ℍ) (w : Fin 3 → ℝ) :
    scalarTerm z 0 1 w=(gaussian z w:ℂ) := by
  simp [scalarTerm,uFactor,vFactor,gaussian,Complex.ofReal_exp]

def base : ℍ := ⟨Complex.I,by simp⟩

def size (z : ℍ) : ℝ := 1+z.re^2+z.im^2

lemma size_pos (z : ℍ) : 0<size z := by unfold size; positivity

/-- Determinant-one completion of squares for the two actual majorants. -/
def coordinates (z : ℍ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun s := ![s 0+z.re*s 2/2,s 1-2*z.re*s 0/(1+z.im^2),s 2]
  invFun w := ![w 0-z.re*w 2/2,w 1+(2*z.re*w 0-z.re^2*w 2)/(1+z.im^2),w 2]
  left_inv s := by
    have h : (1+z.im^2)≠0 := by positivity
    funext i
    fin_cases i
    all_goals simp
    all_goals field_simp
    all_goals ring
  right_inv w := by
    have h : (1+z.im^2)≠0 := by positivity
    funext i
    fin_cases i
    all_goals simp
    all_goals field_simp
    all_goals ring
  map_add' s t := by funext i;fin_cases i <;> simp <;> ring
  map_smul' c s := by funext i;fin_cases i <;> simp <;> ring

lemma coordinates_det (z : ℍ) : LinearMap.det (coordinates z).toLinearMap=1 := by
  rw [←LinearMap.det_toMatrix']
  have hm : LinearMap.toMatrix' (coordinates z).toLinearMap =
      !![1,0,z.re/2;-2*z.re/(1+z.im^2),1,0;0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [LinearMap.toMatrix'_apply,coordinates]
    all_goals ring
  rw [hm]
  simp [Matrix.det_fin_three]

lemma map_coordinates_volume (z : ℍ) :
    Measure.map (coordinates z) volume=(volume : Measure (Fin 3 → ℝ)) := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 3 → ℝ))
    (f:=(coordinates z).toLinearMap) (by rw [coordinates_det];norm_num)
  simpa only [LinearEquiv.coe_coe,coordinates_det,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using h

lemma integral_coordinates (z : ℍ) (f : (Fin 3 → ℝ) → ℝ) :
    (∫w,f w)=∫s,f (coordinates z s) := by
  let H := (coordinates z).toContinuousLinearEquiv.toHomeomorph
  have h := H.measurableEmbedding.integral_map (μ:=(volume : Measure (Fin 3 → ℝ))) f
  change (∫w,f w ∂Measure.map (coordinates z) volume)=∫s,f (coordinates z s) at h
  rwa [map_coordinates_volume] at h

def coefficient (z : ℍ) : Fin 3 → ℝ :=
  ![2*size z/(1+z.im^2),(1+z.im^2)/(2*z.im^2),size z/2]

lemma coefficient_pos (z : ℍ) (i : Fin 3) : 0<coefficient z i := by
  have hs := size_pos z
  have hy := z.im_pos
  fin_cases i <;> dsimp [coefficient] <;> positivity

lemma majorant_sum_coordinates (z : ℍ) (s : Fin 3 → ℝ) :
    majorant base (coordinates z s)+majorant z (coordinates z s)=
      ∑i,coefficient z i*(s i)^2 := by
  have hy := z.im_pos.ne'
  have h : (1+z.im^2)≠0 := by positivity
  simp_rw [TernaryThetaCoordinates.majorant_coordinates]
  simp [base,coordinates,coefficient,size,Fin.sum_univ_succ]
  field_simp
  ring

lemma gaussian_product_coordinates (z : ℍ) (s : Fin 3 → ℝ) :
    gaussian base (coordinates z s)*gaussian z (coordinates z s)=
      ∏i,Real.exp (-(2*Real.pi*coefficient z i)*(s i)^2) := by
  rw [gaussian,gaussian,←Real.exp_add]
  rw [show -2*Real.pi*majorant base (coordinates z s)+ -2*Real.pi*majorant z (coordinates z s)=
      -2*Real.pi*(majorant base (coordinates z s)+majorant z (coordinates z s)) by ring]
  rw [majorant_sum_coordinates,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  ring

lemma integrable_gaussian_product (z : ℍ) :
    Integrable (fun w : Fin 3 → ℝ => gaussian base w*gaussian z w) := by
  let H := (coordinates z).toContinuousLinearEquiv.toHomeomorph
  have hm : MeasurePreserving (coordinates z) volume volume :=
    ⟨H.continuous.measurable,map_coordinates_volume z⟩
  apply (hm.integrable_comp_emb H.measurableEmbedding).mp
  change Integrable (fun s => gaussian base (coordinates z s)*gaussian z (coordinates z s))
  simp_rw [gaussian_product_coordinates]
  exact Integrable.fintype_prod (fun i : Fin 3 => integrable_exp_neg_mul_sq
    (show 0<2*Real.pi*coefficient z i by have h := coefficient_pos z i;positivity))

lemma integral_gaussian_product (z : ℍ) :
    (∫w : Fin 3 → ℝ,gaussian base w*gaussian z w)=
      ∏i,Real.sqrt (Real.pi/(2*Real.pi*coefficient z i)) := by
  rw [integral_coordinates z]
  simp_rw [gaussian_product_coordinates]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (x : ℝ) => Real.exp (-(2*Real.pi*coefficient z i)*x^2))]
  simp_rw [integral_gaussian]

lemma overlap_formula (z : ℍ) :
    (∫w : Fin 3 → ℝ,gaussian base w*gaussian z w)=z.im/(2*size z) := by
  rw [integral_gaussian_product,←Real.sqrt_prod Finset.univ]
  · have he : (∏i,Real.pi/(2*Real.pi*coefficient z i))=(z.im/(2*size z))^2 := by
      have hp := Real.pi_pos.ne'
      have hy := z.im_pos.ne'
      have hs := (size_pos z).ne'
      have h : (1+z.im^2)≠0 := by positivity
      simp [coefficient,Fin.prod_univ_succ]
      field_simp
    rw [he,Real.sqrt_sq (by have h := size_pos z;positivity)]
  · intro i hi
    have h := coefficient_pos z i
    positivity

lemma overlap_base :
    (∫w : Fin 3 → ℝ,gaussian base w*gaussian base w)=(1/4:ℝ) := by
  rw [overlap_formula]
  norm_num [base,size]

end DirichletWeylBound.TernaryThetaRealOverlap
