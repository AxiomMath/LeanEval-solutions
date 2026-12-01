module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian

set_option maxSynthPendingDepth 3

@[expose] public section

/- Generalization of the supplied, locally verified MultidimensionalMellin proof to arbitrary
finite dimension, needed for the fourth positive modulus coordinate of the H-series.
Source SHA256: 760fd2875ddfb55d0dd3e6653b9d1e70aaa53b8cdc4e592c307f0aae25b2636d -/

noncomputable section
namespace DirichletWeylBound.ProductMellin

open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def positive : Set (Space d) := {x | ∀ i, 0 < x i}

def box (a b : Fin d → ℝ) : Set (Space d) := {x | ∀ i, x i ∈ Icc (a i) (b i)}

theorem isCompact_box (a b : Fin d → ℝ) : IsCompact (box a b) := by
  have h : IsCompact {x : Fin d → ℝ | ∀ i, x i ∈ Icc (a i) (b i)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have he : box a b = WithLp.toLp 2 '' {x : Fin d → ℝ | ∀ i, x i ∈ Icc (a i) (b i)} := by
    ext x
    exact ⟨fun hx => ⟨x.ofLp,hx,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact hy⟩
  rw [he]
  exact h.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

def expPoint (u : (Space d)) : (Space d) := WithLp.toLp 2 (fun i => Real.exp (-u i))

def logPoint (x : (Space d)) : (Space d) := WithLp.toLp 2 (fun i => -Real.log (x i))

theorem contDiff_coordinate (i : Fin d) : ContDiff ℝ ∞ (fun x : (Space d) => x i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff

theorem contDiff_expPoint : ContDiff ℝ ∞ (expPoint (d := d)) := by
  exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr (fun i => (contDiff_coordinate i).neg.exp))

theorem expPoint_pos (u : (Space d)) : expPoint u ∈ positive := fun i => Real.exp_pos (-u i)

theorem logPoint_expPoint (u : (Space d)) : logPoint (expPoint u) = u := by
  ext i
  change -Real.log (Real.exp (-u i)) = u i
  rw [Real.log_exp,neg_neg]

theorem expPoint_logPoint {x : (Space d)} (hx : x ∈ positive) : expPoint (logPoint x) = x := by
  ext i
  change Real.exp (- -Real.log (x i)) = x i
  rw [neg_neg,Real.exp_log (hx i)]

theorem expPoint_injective : Function.Injective (expPoint (d := d)) := fun _ _ h => by
  simpa only [logPoint_expPoint] using congrArg logPoint h

theorem expPoint_image : expPoint '' univ = (positive (d := d)) := by
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩; exact expPoint_pos u
  · intro hx; exact ⟨logPoint x,mem_univ _,expPoint_logPoint hx⟩

/-- Exact logarithmic pullback, without any tensor-product assumption on f. -/
def logPullback (f : (Space d) → ℂ) (σ : Fin d → ℝ) (u : (Space d)) : ℂ :=
  Real.exp (-∑ i, σ i * u i) • f (expPoint u)

theorem contDiff_logPullback {f : (Space d) → ℂ} (hf : ContDiff ℝ ∞ f) (σ : Fin d → ℝ) :
    ContDiff ℝ ∞ (logPullback f σ) := by
  have hsum : ContDiff ℝ ∞ (fun u : (Space d) => ∑ i, σ i*u i) :=
    ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_coordinate i))
  exact hsum.neg.exp.smul (hf.comp contDiff_expPoint)

theorem support_logPullback {f : (Space d) → ℂ} {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) :
    Function.support (logPullback f σ) ⊆ box (fun i => -Real.log (b i)) (fun i => -Real.log (a i)) := by
  intro u hu i
  have hn : f (expPoint u) ≠ 0 := by intro h; exact hu (by simp [logPullback,h])
  have h := hs hn i
  have h1 := Real.log_le_log (ha i) h.1
  have h2 := Real.log_le_log (Real.exp_pos (-u i)) h.2
  change Real.log (a i) ≤ Real.log (Real.exp (-u i)) at h1
  change Real.log (Real.exp (-u i)) ≤ Real.log (b i) at h2
  rw [Real.log_exp] at h1 h2
  constructor <;> linarith

theorem hasCompactSupport_logPullback {f : (Space d) → ℂ} {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) : HasCompactSupport (logPullback f σ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_box _ _) (support_logPullback ha hs σ)

def logSchwartz {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i)
    (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) : SchwartzMap (Space d) ℂ :=
  (hasCompactSupport_logPullback ha hs σ).toSchwartzMap (contDiff_logPullback hf σ)

/-- The Mellin integral is defined over the actual positive orthant with the usual Lebesgue measure. -/
def mellin (f : (Space d) → ℂ) (s : Fin d → ℂ) : ℂ :=
  ∫ x in positive, (∏ i, (x i : ℂ)^(s i-1)) * f x

/-- Euclidean coordinates are used only to compute the actual determinant. -/
def coordinates : (Space d) ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def expDerivativePi (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.toSpanSingleton ℝ (-Real.exp (-u i))).comp
    (ContinuousLinearMap.proj i))

theorem hasFDerivAt_expPi (u : Fin d → ℝ) :
    HasFDerivAt (fun v : Fin d → ℝ => fun i => Real.exp (-v i)) (expDerivativePi u) u := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (Real.hasDerivAt_exp (-u i)).comp_hasFDerivAt u
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.neg
  apply h.congr_fderiv
  ext v
  simp [mul_comm]

theorem det_expDerivativePi (u : Fin d → ℝ) :
    (expDerivativePi u).det = ∏ i, -Real.exp (-u i) := by
  rw [expDerivativePi,ContinuousLinearMap.det_pi]
  simp only [ContinuousLinearMap.det_toSpanSingleton]

def expDerivative (u : (Space d)) : (Space d) →L[ℝ] (Space d) :=
  coordinates.symm.toContinuousLinearMap.comp ((expDerivativePi (coordinates u)).comp coordinates.toContinuousLinearMap)

theorem hasFDerivAt_expPoint (u : (Space d)) : HasFDerivAt expPoint (expDerivative u) u := by
  exact coordinates.symm.hasFDerivAt.comp u ((hasFDerivAt_expPi (coordinates u)).comp u coordinates.hasFDerivAt)

theorem det_expDerivative (u : (Space d)) : (expDerivative u).det = ∏ i, -Real.exp (-u i) := by
  have h := LinearMap.det_conj (expDerivativePi (coordinates u)).toLinearMap coordinates.symm.toLinearEquiv
  change (expDerivative u).det = (expDerivativePi (coordinates u)).det at h
  rw [h,det_expDerivativePi]
  rfl

theorem abs_det_expDerivative (u : (Space d)) : |(expDerivative u).det| = ∏ i, Real.exp (-u i) := by
  rw [det_expDerivative,Finset.abs_prod]
  simp only [abs_neg,abs_of_pos (Real.exp_pos _)]

/-- Exact positive-orthant change of variables, with the Euclidean-volume Jacobian retained. -/
theorem integral_positive_eq (F : (Space d) → ℂ) :
    (∫ x in positive, F x) = ∫ u : (Space d), (∏ i, Real.exp (-u i)) • F (expPoint u) := by
  rw [← expPoint_image]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun u _ => (hasFDerivAt_expPoint u).hasFDerivWithinAt) expPoint_injective.injOn]
  simp only [abs_det_expDerivative,Measure.restrict_univ]

theorem exp_cpow_factor (u : ℝ) (s : ℂ) :
    (Real.exp (-u) : ℂ) * (Real.exp (-u) : ℂ)^(s-1) = Complex.exp (-s*u) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos (-u)).ne'),
    ← Complex.ofReal_log (Real.exp_pos (-u)).le,Real.log_exp,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact transformed integrand, including the full d-dimensional Jacobian. -/
theorem jacobian_mellin_integrand (f : (Space d) → ℂ) (s : Fin d → ℂ) (u : (Space d)) :
    (∏ i, Real.exp (-u i)) • ((∏ i, ((expPoint u) i : ℂ)^(s i-1))*f (expPoint u)) =
      Complex.exp (-∑ i, s i*(u i : ℂ)) * f (expPoint u) := by
  change ((∏ i, Real.exp (-u i) : ℝ) : ℂ) * ((∏ i, (Real.exp (-u i) : ℂ)^(s i-1))*f (expPoint u)) = _
  rw [← mul_assoc]
  congr 1
  rw [Complex.ofReal_prod,← Finset.prod_mul_distrib]
  simp only [exp_cpow_factor]
  rw [← Complex.exp_sum]
  congr 1
  simp only [neg_mul,Finset.sum_neg_distrib]

theorem mellin_eq_logIntegral (f : (Space d) → ℂ) (s : Fin d → ℂ) :
    mellin f s = ∫ u : (Space d), Complex.exp (-∑ i, s i*(u i : ℂ)) * f (expPoint u) := by
  rw [mellin,integral_positive_eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (jacobian_mellin_integrand f s)

/-- The exact Euclidean Fourier frequency is Im(s)/(2*pi), coordinate by coordinate. -/
def frequency (s : Fin d → ℂ) : (Space d) := WithLp.toLp 2 (fun i => (s i).im/(2*π))

theorem inner_frequency (s : Fin d → ℂ) (u : (Space d)) :
    (2*π)*(inner ℝ u (frequency s)) = ∑ i, (s i).im*u i := by
  simp only [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [frequency,WithLp.ofLp_toLp,Real.inner_apply]
  field_simp

/-- Exponent separation fixes every sign and every factor of 2*pi. -/
theorem fourier_exponent (s : Fin d → ℂ) (u : (Space d)) :
    Complex.exp (-∑ i, s i*(u i : ℂ)) =
      Complex.exp ((-2*π*(inner ℝ u (frequency s)) : ℝ)*I) *
        (Real.exp (-∑ i, (s i).re*u i) : ℂ) := by
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  have hi := inner_frequency s u
  apply Complex.ext <;> simp
  linarith

/-- Exact multidimensional Mellin/Fourier identity for the actual positive-orthant integral. -/
theorem mellin_eq_fourier (f : (Space d) → ℂ) (s : Fin d → ℂ) :
    mellin f s = 𝓕 (logPullback f (fun i => (s i).re)) (frequency s) := by
  rw [mellin_eq_logIntegral,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with u
  rw [fourier_exponent]
  change _ = Complex.exp _ * ((Real.exp (-∑ i, (s i).re*u i) : ℂ) * f (expPoint u))
  ring

/-- Absolute convergence of the literal Mellin integral. -/
def MellinConvergent (f : (Space d) → ℂ) (s : Fin d → ℂ) : Prop :=
  IntegrableOn (fun x => (∏ i, (x i : ℂ)^(s i-1))*f x) positive

theorem mellinConvergent {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : Continuous f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (s : Fin d → ℂ) :
    MellinConvergent f s := by
  have he : logPullback f (fun _ => 0) = fun u => f (expPoint u) := by
    funext u
    simp [logPullback]
  have hc : HasCompactSupport (fun u => f (expPoint u)) := by
    rw [← he]
    exact hasCompactSupport_logPullback ha hs (fun _ => 0)
  have hcoords (i : Fin d) := (contDiff_coordinate i).continuous
  have hcont : Continuous (fun u : (Space d) => Complex.exp (-∑ i, s i*(u i : ℂ))*f (expPoint u)) := by
    apply Continuous.mul _ (hf.comp contDiff_expPoint.continuous)
    fun_prop
  have hint : Integrable (fun u : (Space d) => Complex.exp (-∑ i, s i*(u i : ℂ))*f (expPoint u)) :=
    hcont.integrable_of_hasCompactSupport hc.mul_left
  rw [MellinConvergent,← expPoint_image,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun u _ => (hasFDerivAt_expPoint u).hasFDerivWithinAt) expPoint_injective.injOn]
  simpa only [abs_det_expDerivative,jacobian_mellin_integrand,IntegrableOn,Measure.restrict_univ] using hint

/-- Mellin's vertical line parametrized by Fourier frequencies; the factor 2*pi is explicit. -/
def fourierLine (σ : Fin d → ℝ) (v : (Space d)) (i : Fin d) : ℂ := σ i + (2*π*v i : ℝ)*I

def spectrum (f : (Space d) → ℂ) (σ : Fin d → ℝ) (v : (Space d)) : ℂ := mellin f (fourierLine σ v)

theorem frequency_fourierLine (σ : Fin d → ℝ) (v : (Space d)) : frequency (fourierLine σ v) = v := by
  ext i
  simp [frequency,fourierLine]

theorem real_fourierLine (σ : Fin d → ℝ) (v : (Space d)) : (fun i => (fourierLine σ v i).re) = σ := by
  funext i
  simp [fourierLine]

theorem spectrum_eq_fourier (f : (Space d) → ℂ) (σ : Fin d → ℝ) :
    spectrum f σ = 𝓕 (logPullback f σ) := by
  funext v
  rw [spectrum,mellin_eq_fourier,frequency_fourierLine,real_fourierLine]

theorem integrable_spectrum {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) :
    Integrable (spectrum f σ) := by
  rw [spectrum_eq_fourier]
  exact (𝓕 (logSchwartz hf ha hs σ)).integrable

theorem spectrum_decay {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (Space d), (1+‖v‖)^N * ‖spectrum f σ v‖ ≤ C := by
  let F := 𝓕 (logSchwartz hf ha hs σ)
  let C := (2:ℝ)^N * ((Finset.Iic (N,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) F
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro v
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,0)) le_rfl le_rfl F v
  have h' : (1+‖v‖)^N * ‖F v‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using h
  rw [spectrum_eq_fourier]
  exact h'.trans (le_max_left _ _)

/-- The separated product of d inverse Mellin powers. -/
def inverseWeight (σ : Fin d → ℝ) (x : (Space d)) : ℂ := ∏ i, (x i : ℂ)^(-(σ i : ℂ))

theorem inverseWeight_eq_exp (σ : Fin d → ℝ) {x : (Space d)} (hx : x ∈ positive) :
    inverseWeight σ x = Complex.exp (-(∑ i, σ i*Real.log (x i) : ℝ)) := by
  calc
    _ = ∏ i, Complex.exp (-(σ i : ℂ)*(Real.log (x i) : ℂ)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hx i).ne'),← Complex.ofReal_log (hx i).le]
      congr 1
      ring
    _ = _ := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      simp only [neg_mul,Finset.sum_neg_distrib]

theorem logPullback_at_logPoint (f : (Space d) → ℂ) (σ : Fin d → ℝ) {x : (Space d)} (hx : x ∈ positive) :
    logPullback f σ (logPoint x) = Real.exp (∑ i, σ i*Real.log (x i)) • f x := by
  rw [logPullback,expPoint_logPoint hx]
  congr 2
  change -∑ i, σ i * -Real.log (x i) = _
  simp only [mul_neg,Finset.sum_neg_distrib,neg_neg]

/-- Fourier inversion of the actual logarithmic transform gives separated Mellin inversion. -/
theorem inversion {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ)
    {x : (Space d)} (hx : x ∈ positive) :
    f x = inverseWeight σ x * 𝓕⁻ (spectrum f σ) (logPoint x) := by
  let g := logSchwartz hf ha hs σ
  have hi : 𝓕⁻ (𝓕 (logPullback f σ)) (logPoint x) = logPullback f σ (logPoint x) :=
    g.integrable.fourierInv_fourier_eq (𝓕 g).integrable g.continuous.continuousAt
  rw [spectrum_eq_fourier,hi,logPullback_at_logPoint f σ hx,inverseWeight_eq_exp σ hx]
  change f x = Complex.exp _ * (((Real.exp (∑ i, σ i*Real.log (x i)) : ℂ))*f x)
  rw [Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  simp

/-- The ordinary vertical Mellin line, parametrized without Fourier's 2*pi rescaling. -/
def verticalLine (σ : Fin d → ℝ) (t : (Space d)) (i : Fin d) : ℂ := σ i + (t i : ℂ)*I

def verticalSpectrum (f : (Space d) → ℂ) (σ : Fin d → ℝ) (t : (Space d)) : ℂ := mellin f (verticalLine σ t)

theorem fourierLine_smul (σ : Fin d → ℝ) (t : (Space d)) :
    fourierLine σ ((2*π)⁻¹ • t) = verticalLine σ t := by
  funext i
  simp [fourierLine,verticalLine]
  field_simp

theorem verticalSpectrum_eq (f : (Space d) → ℂ) (σ : Fin d → ℝ) :
    verticalSpectrum f σ = fun t => spectrum f σ ((2*π)⁻¹ • t) := by
  funext t
  rw [spectrum,fourierLine_smul]
  rfl

theorem integrable_verticalSpectrum {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) :
    Integrable (verticalSpectrum f σ) := by
  rw [verticalSpectrum_eq]
  exact (integrable_spectrum hf ha hs σ).comp_smul (inv_ne_zero (by positivity))

theorem vertical_decay {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : (Space d), (1+‖t‖)^N * ‖verticalSpectrum f σ t‖ ≤ C := by
  obtain ⟨C,hC,hF⟩ := spectrum_decay hf ha hs σ N
  refine ⟨(1+2*π)^N*C,by positivity,?_⟩
  intro t
  rw [verticalSpectrum_eq]
  have he : ‖t‖ = (2*π)*‖(2*π)⁻¹ • t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<(2*π)⁻¹)]
    field_simp
  have hb : 1+‖t‖ ≤ (1+2*π)*(1+‖(2*π)⁻¹ • t‖) := by
    rw [he]
    nlinarith [norm_nonneg ((2*π)⁻¹ • t),Real.pi_pos]
  calc
    _ ≤ ((1+2*π)*(1+‖(2*π)⁻¹ • t‖))^N * ‖spectrum f σ ((2*π)⁻¹ • t)‖ := by gcongr
    _ = (1+2*π)^N * ((1+‖(2*π)⁻¹ • t‖)^N * ‖spectrum f σ ((2*π)⁻¹ • t)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hF _) (by positivity)

/-- The inverse Mellin phase in ordinary vertical coordinates. -/
def inversePhase (x t : (Space d)) : ℂ := Complex.exp (-(∑ i, t i*Real.log (x i) : ℝ)*I)

theorem norm_inversePhase (x t : (Space d)) : ‖inversePhase x t‖ = 1 := by
  simp [inversePhase,Complex.norm_exp]

theorem continuous_inversePhase (x : (Space d)) : Continuous (inversePhase x) := by
  have hcoords (i : Fin d) := (contDiff_coordinate i).continuous
  unfold inversePhase
  fun_prop

theorem inversePhase_eq (x v : (Space d)) :
    inversePhase x ((2*π) • v) = Complex.exp ((2*π*(inner ℝ v (logPoint x)) : ℝ)*I) := by
  simp [inversePhase,logPoint,PiLp.inner_apply,Finset.mul_sum,Finset.sum_neg_distrib,
    mul_assoc,mul_left_comm,mul_comm]

theorem verticalSpectrum_smul (f : (Space d) → ℂ) (σ : Fin d → ℝ) (v : (Space d)) :
    verticalSpectrum f σ ((2*π) • v) = spectrum f σ v := by
  simp only [verticalSpectrum_eq,smul_smul,inv_mul_cancel₀ (show (2*π:ℝ) ≠ 0 by positivity),one_smul]

/-- The inverse Mellin integrand is absolutely integrable, not merely formally integrated. -/
theorem integrable_inverse_integrand {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ) (x : (Space d)) :
    Integrable (fun t => inversePhase x t * verticalSpectrum f σ t) :=
  (integrable_verticalSpectrum hf ha hs σ).bdd_mul (continuous_inversePhase x).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => (norm_inversePhase x t).le))

/-- Mellin inversion with the exact (2*pi)^(-d) normalization and separated coordinate powers. -/
theorem inversion_integral {f : (Space d) → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ)
    {x : (Space d)} (hx : x ∈ positive) :
    f x = ((2*π:ℝ)^d : ℂ)⁻¹ * inverseWeight σ x *
      ∫ t : (Space d), inversePhase x t * verticalSpectrum f σ t := by
  rw [inversion hf ha hs σ hx,Real.fourierInv_eq']
  have he : (fun v : (Space d) => Complex.exp ((2*π*(inner ℝ v (logPoint x)) : ℝ)*I) • spectrum f σ v) =
      (fun v : (Space d) => inversePhase x ((2*π) • v) * verticalSpectrum f σ ((2*π) • v)) := by
    funext v
    rw [inversePhase_eq,verticalSpectrum_smul,smul_eq_mul]
  rw [he]
  have hc := Measure.integral_comp_smul volume
    (fun t : (Space d) => inversePhase x t * verticalSpectrum f σ t) (2*π)
  rw [hc]
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  rw [hd,abs_of_pos (by positivity : (0:ℝ)<((2*π)^d)⁻¹)]
  change inverseWeight σ x * (((((2*π)^d)⁻¹ : ℝ) : ℂ) * _) = _
  push_cast
  ring

/-- Exact separated complex powers, with no branch ambiguity on the positive orthant. -/
theorem inverseWeight_mul_phase (σ : Fin d → ℝ) {x : Space d} (hx : x ∈ positive) (t : Space d) :
    inverseWeight σ x * inversePhase x t = ∏ i, (x i : ℂ)^(-verticalLine σ t i) := by
  have hp (i : Fin d) : (x i : ℂ)^(-verticalLine σ t i) =
      Complex.exp ((Real.log (x i) : ℂ)*(-verticalLine σ t i)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hx i).ne'),← Complex.ofReal_log (hx i).le]
  simp_rw [hp]
  rw [← Complex.exp_sum,inverseWeight_eq_exp σ hx,inversePhase,← Complex.exp_add]
  congr 1
  simp only [verticalLine,mul_neg,mul_add,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  push_cast
  simp only [neg_add,mul_comm,mul_left_comm]
  rw [mul_neg,Finset.mul_sum]

/-- The ordinary separated Mellin inversion used by positive multiple Dirichlet series. -/
theorem inversion_separated {f : Space d → ℂ} {a b : Fin d → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b) (σ : Fin d → ℝ)
    {x : Space d} (hx : x ∈ positive) :
    f x = ((2*π:ℝ)^d : ℂ)⁻¹ * ∫ t : Space d,
      verticalSpectrum f σ t * ∏ i, (x i : ℂ)^(-verticalLine σ t i) := by
  rw [inversion_integral hf ha hs σ hx,mul_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← mul_assoc,inverseWeight_mul_phase σ hx]
  ring

end DirichletWeylBound.ProductMellin
