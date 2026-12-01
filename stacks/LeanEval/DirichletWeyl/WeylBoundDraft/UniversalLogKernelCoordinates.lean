module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedUniversalKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhExpChangeVariables
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogCoshPolynomialBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSchwartzSeed

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.UniversalLogKernelCoordinates
open Real MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

lemma measurable_integrand {φ ψ : ℝ→ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) (X : ℝ) :
    Measurable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X)) := by
  unfold Function.uncurry CommonSeedUniversalKernel.integrand
  fun_prop

lemma norm_integrand (φ ψ : ℝ→ℂ) (X y v : ℝ) :
    ‖CommonSeedUniversalKernel.integrand φ ψ X y v‖ =
      ‖φ y‖ * ‖ψ (X^2*y/(v^2+y^2))‖ / y^2 := by
  have he : ‖Complex.exp (2*Real.pi*Complex.I*(((-v-X^2*v/(v^2+y^2)):ℝ):ℂ))‖=1 := by
    rw [show 2*Real.pi*Complex.I*(((-v-X^2*v/(v^2+y^2)):ℝ):ℂ) =
      ((2*Real.pi*(-v-X^2*v/(v^2+y^2)):ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]
  simp only [CommonSeedUniversalKernel.integrand,norm_div,norm_mul,RCLike.norm_conj,he,
    one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma denominator (y u : ℝ) : (y*sinh u)^2+y^2=y^2*(cosh u)^2 := by
  have h : (sinh u)^2+1=(cosh u)^2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  calc
    _ = y^2*((sinh u)^2+1) := by ring
    _ = _ := by rw [h]

lemma height {X y : ℝ} (hy : 0<y) (u : ℝ) :
    X^2*y/((y*sinh u)^2+y^2)=X^2/(y*(cosh u)^2) := by
  rw [denominator]
  field_simp

lemma log_height {X : ℝ} (hX : 0<X) (r u : ℝ) :
    log (X^2*exp r/((exp r*sinh u)^2+(exp r)^2)) =
      2*log X-r-2*log (cosh u) := by
  rw [height (exp_pos r),log_div (pow_ne_zero _ hX.ne')
    (mul_ne_zero (exp_ne_zero r) (pow_ne_zero _ (cosh_pos u).ne')),
    log_mul (exp_ne_zero r) (pow_ne_zero _ (cosh_pos u).ne'),log_exp,log_pow,log_pow]
  ring

lemma sqrt_height {X y : ℝ} (hX : 0<X) (hy : 0<y) (u : ℝ) :
    sqrt y * sqrt (X^2*y/((y*sinh u)^2+y^2))=X/cosh u := by
  rw [height hy,←sqrt_mul hy.le]
  have h : y*(X^2/(y*(cosh u)^2))=(X/cosh u)^2 := by field_simp
  rw [h,Real.sqrt_sq (div_nonneg hX.le (cosh_pos u).le)]

/-- The exact absolute density after both genuine coordinate changes. -/
theorem norm_transform (F G : ℝ→ℂ) {X : ℝ} (hX : 0<X) (r u : ℝ) :
    ‖SinhExpChangeVariables.transform
      (CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X) r u‖ =
      X*‖F r‖*‖G (2*log X-r-2*log (cosh u))‖ := by
  rw [SinhExpChangeVariables.transform,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos (exp_pos r) (mul_pos (exp_pos r) (cosh_pos u))),norm_integrand]
  simp only [LogSchwartzSeed.seed,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),log_exp,log_height hX]
  have hs := sqrt_height hX (exp_pos r) u
  have he := exp_ne_zero r
  have hc := (cosh_pos u).ne'
  calc
    _ = (cosh u*(sqrt (exp r)*sqrt (X^2*exp r/((exp r*sinh u)^2+(exp r)^2)))) *
        ‖F r‖*‖G (2*log X-r-2*log (cosh u))‖ := by field_simp
    _ = _ := by rw [hs]; field_simp

lemma measurable_transform {F G : ℝ→ℂ} (hF : Measurable F) (hG : Measurable G) (X : ℝ) :
    Measurable (Function.uncurry (SinhExpChangeVariables.transform
      (CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X))) := by
  have hK := measurable_integrand (LogSchwartzSeed.measurable hF) (LogSchwartzSeed.measurable hG) X
  unfold Function.uncurry SinhExpChangeVariables.transform
  exact (by fun_prop : Measurable (fun p : ℝ×ℝ => exp p.1*(exp p.1*cosh p.2))).smul
    (hK.comp (by fun_prop : Measurable (fun p : ℝ×ℝ => (exp p.1,exp p.1*sinh p.2))))

/-- Genuine joint absolute integrability from explicit polynomial logarithmic envelopes. -/
theorem integrable_of_envelopes {F G : ℝ→ℂ} (hF : Measurable F) (hG : Measurable G)
    {CF CG X : ℝ} (hCF : 0≤CF) (hCG : 0≤CG) (hX : 0<X)
    (hFd : ∀r,(1+|r|)^4*‖F r‖≤CF) (hGd : ∀s,(1+|s|)^2*‖G s‖≤CG) :
    Integrable (Function.uncurry
      (CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  let K := CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X
  let C := X*(CF*CG*(1+2*log 2+|2*log X|)^2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hb (r u : ℝ) : ‖SinhExpChangeVariables.transform K r u‖≤
      C*LogCoshPolynomialBound.weight r*LogCoshPolynomialBound.weight u := by
    rw [norm_transform F G hX]
    simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left
      (LogCoshPolynomialBound.bound F G CF CG (2*log X) r u hCF hCG hFd hGd) hX.le
  have hm := measurable_transform hF hG X
  apply SinhExpChangeVariables.integrable_of_transform K
    (measurable_integrand (LogSchwartzSeed.measurable hF) (LogSchwartzSeed.measurable hG) X).aestronglyMeasurable
  · intro r
    exact (LogCoshPolynomialBound.integrable_weight.const_mul
      (C*LogCoshPolynomialBound.weight r)).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall (hb r))
  · exact (LogCoshPolynomialBound.integrable_product_weight C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hb p.1 p.2)

/-- Schwartz profiles imply actual absolute integrability of the literal universal kernel. -/
theorem integrable (F G : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0<X) :
    Integrable (Function.uncurry
      (CommonSeedUniversalKernel.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  obtain ⟨CF,hCF,hFd⟩ := LogSchwartzSeed.polynomial_envelope F 4
  obtain ⟨CG,hCG,hGd⟩ := LogSchwartzSeed.polynomial_envelope G 2
  exact integrable_of_envelopes F.continuous.measurable G.continuous.measurable hCF hCG hX hFd hGd

/-- The actual iterated universal value is the absolutely integrable product integral. -/
theorem value_eq_product (F G : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X =
      ∫p : ℝ×ℝ, CommonSeedUniversalKernel.integrand
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X p.1 p.2
        ∂((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  exact (integral_prod _ (integrable F G hX)).symm

end DirichletWeylBound.UniversalLogKernelCoordinates
