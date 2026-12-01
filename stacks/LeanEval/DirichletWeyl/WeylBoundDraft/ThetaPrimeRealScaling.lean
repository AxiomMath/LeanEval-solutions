module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ThetaPrimeRealScaling
open UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaPartialDerivatives
open TernaryThetaSchwartz TernaryThetaOddSchwartz

/-- Actual positive dilation and real translation of the target half-plane. -/
def point (a : ℝ) (ha : 0<a) (b : ℝ) (τ : ℍ) : ℍ :=
  ⟨(a:ℂ)*(τ:ℂ)+(b:ℂ),by simpa using mul_pos ha τ.im_pos⟩

lemma point_re (a : ℝ) (ha : 0<a) (b : ℝ) (τ : ℍ) : (point a ha b τ).re=a*τ.re+b := by
  simp [point]
lemma point_im (a : ℝ) (ha : 0<a) (b : ℝ) (τ : ℍ) : (point a ha b τ).im=a*τ.im := by
  simp [point]

lemma quadratic_smul (s : ℝ) (w : Fin 3→ℝ) : quadratic (s • w)=s^2*quadratic w := by
  simp only [quadratic,Pi.smul_apply,smul_eq_mul]
  ring

lemma majorant_smul (s : ℝ) (z : ℍ) (w : Fin 3→ℝ) : majorant z (s • w)=s^2*majorant z w := by
  simp only [TernaryThetaCoordinates.majorant_coordinates,Pi.smul_apply,smul_eq_mul]
  ring

lemma negative_smul (s : ℝ) (z : ℍ) (w : Fin 3→ℝ) : negative z (s • w)=s*negative z w := by
  simp only [negative_formula,Pi.smul_apply,smul_eq_mul]
  ring

lemma scalarTerm_smul (s : ℝ) (z : ℍ) (u v : ℝ) (w : Fin 3→ℝ) :
    scalarTerm z u v (s • w)=scalarTerm z (s^2*u) (s^2*v) w := by
  simp only [scalarTerm,uFactor,vFactor,quadratic_smul,majorant_smul]
  congr 1
  push_cast
  ring

lemma gaussian_smul (s : ℝ) (hs : s≠0) (z τ : ℍ) (w : Fin 3→ℝ) :
    gaussian z τ (s • w)=gaussian z (point (s^2) (sq_pos_of_ne_zero hs) 0 τ) w := by
  simp only [gaussian_apply,scalarTerm_smul,point_re,point_im,add_zero]

lemma test_smul (s : ℝ) (hs : s≠0) (z τ : ℍ) (w : Fin 3→ℝ) :
    test z τ (s • w)=(s:ℂ)*test z (point (s^2) (sq_pos_of_ne_zero hs) 0 τ) w := by
  simp only [test_apply,negative_smul,scalarTerm_smul,point_re,point_im,add_zero,
    Complex.ofReal_mul,mul_assoc]

lemma sqrt_square_scale (s v : ℝ) (hs : 0≤s) : Real.sqrt (s^2*v)=s*Real.sqrt v := by
  rw [Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]

lemma threeHalf_square_scale (s v : ℝ) (hs : 0≤s) (hv : 0≤v) :
    (s^2*v)^(3/2:ℝ)=s^3*v^(3/2:ℝ) := by
  rw [Real.mul_rpow (sq_nonneg s) hv,←Real.rpow_natCast s 2,←Real.rpow_mul hs]
  norm_num

/-- Exact normalization on the p⁻² target dilation, even real test. -/
lemma sqrt_inverse_square (s v : ℝ) (hs : 0<s) : Real.sqrt (s⁻¹^2*v)=s⁻¹*Real.sqrt v :=
  sqrt_square_scale _ _ (inv_nonneg.mpr hs.le)

/-- Exact normalization on the p⁻² target dilation, odd real test. -/
lemma threeHalf_inverse_square (s v : ℝ) (hs : 0<s) (hv : 0≤v) :
    (s⁻¹^2*v)^(3/2:ℝ)=s⁻¹^3*v^(3/2:ℝ) :=
  threeHalf_square_scale _ _ (inv_nonneg.mpr hs.le) hv

lemma gaussian_translate (z τ : ℍ) (b : ℝ) (w : Fin 3→ℝ) :
    gaussian z (point 1 zero_lt_one b τ) w=
      Complex.exp (((2*Real.pi*b*quadratic w:ℝ):ℂ)*Complex.I)*gaussian z τ w := by
  simp only [gaussian_apply,point_re,point_im,one_mul,scalarTerm,uFactor,vFactor,←Complex.exp_add]
  congr 1
  push_cast
  ring

lemma test_translate (z τ : ℍ) (b : ℝ) (w : Fin 3→ℝ) :
    test z (point 1 zero_lt_one b τ) w=
      Complex.exp (((2*Real.pi*b*quadratic w:ℝ):ℂ)*Complex.I)*test z τ w := by
  have ht (τ : ℍ) : test z τ w=(negative z w:ℂ)*gaussian z τ w := by
    rw [test_apply,gaussian_apply]
  rw [ht,gaussian_translate,ht]
  ring

end DirichletWeylBound.ThetaPrimeRealScaling
