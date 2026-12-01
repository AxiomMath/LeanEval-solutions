module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKConnection
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinNonzeroKernel

open MeasureTheory Complex EisensteinKernel PoincareFourier
open scoped ENNReal NNReal

/-- Universal Eisenstein kernel with the actual negative Fourier phase. -/
def unitFourierKernel (s : ℂ) (a x : ℝ) : ℂ := unitKernel s x * phase (-a*x)

theorem norm_unitFourierKernel (s : ℂ) (a x : ℝ) :
    ‖unitFourierKernel s a x‖ = ‖unitKernel s x‖ := by
  simp [unitFourierKernel,norm_phase]

theorem integrable_unitFourierKernel {s : ℂ} (hs : 1/2 < s.re) (a : ℝ) :
    Integrable (unitFourierKernel s a) := by
  apply (integrable_unitKernel hs).norm.mono'
  · exact ((continuous_unitKernel s).mul (by unfold phase; fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => (norm_unitFourierKernel s a x).le)

/-- The oscillatory Laplace integral has the same absolute majorant as the zero mode. -/
def laplaceFourierKernel (s : ℂ) (a x t : ℝ) : ℂ := laplaceKernel s x t * phase (-a*x)

theorem measurable_laplaceFourierKernel (s : ℂ) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => laplaceFourierKernel s a p.1 p.2) := by
  unfold laplaceFourierKernel phase
  exact (measurable_laplaceKernel s).mul (by fun_prop)

theorem integrable_laplaceFourierKernel {s : ℂ} (hs : 1/2 < s.re) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => laplaceFourierKernel s a p.1 p.2)
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
  apply (integrable_laplace hs).norm.mono' (measurable_laplaceFourierKernel s a).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by simp [laplaceFourierKernel,norm_phase])

theorem integral_laplaceFourier_t {s : ℂ} (hs : 0 < s.re) (a x : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), laplaceFourierKernel s a x t) =
      unitFourierKernel s a x * Gamma s := by
  simp only [laplaceFourierKernel]
  rw [integral_mul_const,integral_laplace_t hs]
  simp only [unitFourierKernel]
  ring

/-- Gaussian Fourier integration gives the actual Schlaefli kernel, including its scale. -/
theorem integral_laplaceFourier_x (s : ℂ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, laplaceFourierKernel s a x t) =
      (Real.sqrt Real.pi : ℂ) * BesselKConnection.gammaKernel (s-1/2) (2*Real.pi*|a|) t := by
  have hex (x : ℝ) : -((1+x^2 : ℝ) : ℂ)*(t : ℂ) +
      2*(Real.pi : ℂ)*I*((-a*x : ℝ) : ℂ) =
      -(t : ℂ)*(x : ℂ)^2 + (-2*(Real.pi : ℂ)*I*(a : ℂ))*(x : ℂ) - (t : ℂ) := by
    push_cast
    ring
  have heq (x : ℝ) : laplaceFourierKernel s a x t = (t : ℂ)^(s-1) *
      Complex.exp (-(t : ℂ)*(x : ℂ)^2 + (-2*(Real.pi : ℂ)*I*(a : ℂ))*(x : ℂ) - (t : ℂ)) := by
    unfold laplaceFourierKernel laplaceKernel phase
    rw [mul_assoc,← Complex.exp_add,hex]
  simp_rw [heq]
  rw [integral_const_mul]
  have h := integral_cexp_quadratic (b := -(t : ℂ)) (by simpa using ht)
    (-2*(Real.pi : ℂ)*I*(a : ℂ)) (-(t : ℂ))
  simp only [neg_neg] at h
  rw [show (fun x : ℝ => Complex.exp (-(t : ℂ)*(x : ℂ)^2 +
      (-2*(Real.pi : ℂ)*I*(a : ℂ))*(x : ℂ) - (t : ℂ))) =
      (fun x : ℝ => Complex.exp (-(t : ℂ)*(x : ℂ)^2 +
      (-2*(Real.pi : ℂ)*I*(a : ℂ))*(x : ℂ) + -(t : ℂ))) by rfl,h]
  have hp : (Real.pi : ℂ)^(1/2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have h := Complex.ofReal_cpow Real.pi_pos.le (1/2 : ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    simpa using h.symm
  rw [div_cpow_ofReal_nonneg Real.pi_pos.le ht.le,hp]
  have he : -(t : ℂ) - (-2*(Real.pi : ℂ)*I*(a : ℂ))^2 / (4*-(t : ℂ)) =
      -(t : ℂ) - ((2*Real.pi*|a| : ℝ) : ℂ)^2 / (4*(t : ℂ)) := by
    have ha : ((|a| : ℝ) : ℂ)^2 = (a : ℂ)^2 := by exact_mod_cast sq_abs a
    push_cast
    simp only [mul_pow,ha,I_sq]
    field_simp
  rw [he,BesselKConnection.gammaKernel]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have htP : (t : ℂ)^(s-1) / (t : ℂ)^(1/2 : ℂ) = (t : ℂ)^((s-1/2)-1) := by
    rw [← cpow_sub _ _ htC]
    congr 1
    ring
  calc
    _ = (Real.sqrt Real.pi : ℂ) * Complex.exp (-(t : ℂ)-((2*Real.pi*|a| : ℝ) : ℂ)^2/(4*(t : ℂ))) *
      ((t : ℂ)^(s-1) / (t : ℂ)^(1/2 : ℂ)) := by ring
    _ = _ := by rw [htP]; ring

/-- The universal oscillatory integral is the actual Bessel K function. -/
theorem integral_unitFourierKernel {s : ℂ} (hs : 1/2 < s.re) {a : ℝ} (ha : a ≠ 0) :
    (∫ x : ℝ, unitFourierKernel s a x) =
      (Real.sqrt Real.pi : ℂ) * (2*((Real.pi*|a| : ℝ) : ℂ)^(s-1/2) *
        BesselK.K (s-1/2) (2*Real.pi*|a|)) / Gamma s := by
  apply (eq_div_iff (Gamma_ne_zero_of_re_pos (by linarith))).mpr
  have hf := integral_integral_swap (f := laplaceFourierKernel s a) (integrable_laplaceFourierKernel hs a)
  simp_rw [integral_laplaceFourier_t (by linarith : 0 < s.re)] at hf
  rw [integral_mul_const] at hf
  rw [hf]
  trans ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt Real.pi : ℂ) *
    BesselKConnection.gammaKernel (s-1/2) (2*Real.pi*|a|) t
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact integral_laplaceFourier_x s a ht
  rw [integral_const_mul,BesselKConnection.gamma_representation _ (by positivity)]
  congr 3
  congr 1
  push_cast
  ring

/-- Elementary pi powers reduce the Gaussian normalization to the conventional one. -/
theorem pi_prefactor (s : ℂ) (a : ℝ) :
    (Real.sqrt Real.pi : ℂ) * ((Real.pi*|a| : ℝ) : ℂ)^(s-1/2) =
      (Real.pi : ℂ)^s * ((|a| : ℝ) : ℂ)^(s-1/2) := by
  have hp : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ)^(1/2 : ℂ) := by
    have h := Complex.ofReal_cpow Real.pi_pos.le (1/2 : ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    simpa using h
  rw [hp,ofReal_mul,mul_cpow_ofReal_nonneg Real.pi_pos.le (abs_nonneg a),← mul_assoc,
    ← cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero)]
  congr 2
  ring

theorem integral_unitFourierKernel_normalized {s : ℂ} (hs : 1/2 < s.re) {a : ℝ} (ha : a ≠ 0) :
    (∫ x : ℝ, unitFourierKernel s a x) =
      (2*(Real.pi : ℂ)^s / Gamma s) * ((|a| : ℝ) : ℂ)^(s-1/2) *
        BesselK.K (s-1/2) (2*Real.pi*|a|) := by
  rw [integral_unitFourierKernel hs ha]
  calc
    _ = (2/Gamma s)*((Real.sqrt Real.pi : ℂ)*((Real.pi*|a| : ℝ) : ℂ)^(s-1/2)) *
      BesselK.K (s-1/2) (2*Real.pi*|a|) := by ring
    _ = _ := by rw [pi_prefactor]; ring

/-- Actual height and modulus kernel, with real Fourier frequency. -/
def powerFourierKernel (s : ℂ) (C y a v : ℝ) : ℂ := powerKernel s C y v * phase (-a*v)

theorem norm_powerFourierKernel (s : ℂ) (C y a v : ℝ) :
    ‖powerFourierKernel s C y a v‖ = ‖powerKernel s C y v‖ := by
  simp [powerFourierKernel,norm_phase]

theorem powerFourierKernel_scale (s : ℂ) {C y : ℝ} (hC : C ≠ 0) (hy : 0 < y) (a v : ℝ) :
    powerFourierKernel s C y a v =
      ((1/(C^2*y) : ℝ) : ℂ)^s * unitFourierKernel s (a*y) (v/y) := by
  rw [powerFourierKernel,powerKernel_scale s hC hy,unitFourierKernel,mul_assoc]
  congr 2
  congr 1
  field_simp

theorem integrable_powerFourierKernel {s : ℂ} (hs : 1/2 < s.re) {C y : ℝ}
    (hC : C ≠ 0) (hy : 0 < y) (a : ℝ) : Integrable (powerFourierKernel s C y a) := by
  change Integrable (fun v => powerFourierKernel s C y a v)
  simp_rw [powerFourierKernel_scale s hC hy,div_eq_mul_inv]
  exact ((integrable_unitFourierKernel hs (a*y)).comp_mul_right' (inv_ne_zero hy.ne')).const_mul _

theorem kernel_seed_zero (s : ℂ) (n : ℤ) (C y v : ℝ) :
    kernel n 0 (NonholomorphicEisenstein.heightPower s) C y v = powerFourierKernel s C y n v := by
  simp [kernel,NonholomorphicEisenstein.heightPower,powerFourierKernel,powerKernel,mul_comm]

theorem integral_powerFourierKernel_scale (s : ℂ) {C y : ℝ} (hC : C ≠ 0) (hy : 0 < y) (a : ℝ) :
    (∫ v : ℝ, powerFourierKernel s C y a v) =
      ((1/(C^2*y) : ℝ) : ℂ)^s * (y : ℂ) * ∫ v : ℝ, unitFourierKernel s (a*y) v := by
  simp_rw [powerFourierKernel_scale s hC hy,div_eq_mul_inv]
  rw [integral_const_mul,Measure.integral_comp_mul_right]
  simp only [inv_inv,abs_of_pos hy,Complex.real_smul]
  ring

/-- The precise nonzero mode, with the conventional square-root height factor. -/
theorem integral_powerFourierKernel {s : ℂ} (hs : 1/2 < s.re) {C y a : ℝ}
    (hC : 0 < C) (hy : 0 < y) (ha : a ≠ 0) :
    (∫ v : ℝ, powerFourierKernel s C y a v) =
      (2*(Real.pi : ℂ)^s / Gamma s) * ((|a| : ℝ) : ℂ)^(s-1/2) *
        (Real.sqrt y : ℂ) * BesselK.K (s-1/2) (2*Real.pi*|a| *y) / (C : ℂ)^(2*s) := by
  rw [integral_powerFourierKernel_scale s hC.ne' hy,scale_prefactor s hC hy,
    integral_unitFourierKernel_normalized hs (mul_ne_zero ha hy.ne'),abs_mul,abs_of_pos hy,
    ofReal_mul,mul_cpow_ofReal_nonneg (abs_nonneg a) hy.le]
  rw [show 2*Real.pi*(|a| *y) = 2*Real.pi*|a| *y by ring]
  have hyP : (y : ℂ)^(1-s) * (y : ℂ)^(s-1/2) = (Real.sqrt y : ℂ) := by
    rw [← cpow_add _ _ (by exact_mod_cast hy.ne'),show (1-s)+(s-1/2) = (1/2 : ℂ) by ring]
    have h := Complex.ofReal_cpow hy.le (1/2 : ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    simpa using h.symm
  calc
    _ = (2*(Real.pi : ℂ)^s / Gamma s) * ((|a| : ℝ) : ℂ)^(s-1/2) *
      ((y : ℂ)^(1-s)*(y : ℂ)^(s-1/2)) * BesselK.K (s-1/2) (2*Real.pi*|a| *y) / (C : ℂ)^(2*s) := by ring
    _ = _ := by rw [hyP]

/-- The unscaled quadratic kernel in the classical Fourier integral. -/
def rawFourierKernel (s : ℂ) (y a v : ℝ) : ℂ :=
  ((v^2+y^2 : ℝ) : ℂ)^(-s) * phase (-a*v)

theorem powerFourierKernel_one (s : ℂ) {y : ℝ} (hy : 0 < y) (a v : ℝ) :
    powerFourierKernel s 1 y a v = (y : ℂ)^s * rawFourierKernel s y a v := by
  simp only [powerFourierKernel,powerKernel,rawFourierKernel,one_pow,one_mul]
  rw [ofReal_div,div_cpow_ofReal_nonneg hy.le (by positivity),div_eq_mul_inv,← cpow_neg]
  ring

theorem integrable_rawFourierKernel {s : ℂ} (hs : 1/2 < s.re) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    Integrable (rawFourierKernel s y a) := by
  have h := (integrable_powerFourierKernel hs one_ne_zero hy a).const_mul ((y : ℂ)^s)⁻¹
  convert h using 1
  funext v
  rw [powerFourierKernel_one s hy]
  field_simp [cpow_ne_zero_iff.mpr (Or.inl (show (y : ℂ) ≠ 0 by exact_mod_cast hy.ne'))]

/-- Exact classical Fourier integral, for any nonzero real frequency and Re(s)>1/2. -/
theorem integral_rawFourierKernel {s : ℂ} (hs : 1/2 < s.re) {y a : ℝ}
    (hy : 0 < y) (ha : a ≠ 0) :
    (∫ v : ℝ, rawFourierKernel s y a v) =
      (2*(Real.pi : ℂ)^s / Gamma s) * ((|a| : ℝ) : ℂ)^(s-1/2) *
        (y : ℂ)^(1/2-s) * BesselK.K (s-1/2) (2*Real.pi*|a| * y) := by
  have h := integral_powerFourierKernel hs (C := 1) zero_lt_one hy ha
  simp only [ofReal_one,one_cpow,div_one] at h
  simp_rw [powerFourierKernel_one s hy] at h
  rw [integral_const_mul] at h
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hp : (y : ℂ)^s * (y : ℂ)^(1/2-s) = (Real.sqrt y : ℂ) := by
    rw [← cpow_add _ _ hyC,show s+(1/2-s) = (1/2 : ℂ) by ring]
    have h := Complex.ofReal_cpow hy.le (1/2 : ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    simpa using h.symm
  apply mul_left_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hyC) : (y : ℂ)^s ≠ 0)
  rw [h]
  calc
    _ = (2*(Real.pi : ℂ)^s / Gamma s) * ((|a| : ℝ) : ℂ)^(s-1/2) *
      ((y : ℂ)^s*(y : ℂ)^(1/2-s)) * BesselK.K (s-1/2) (2*Real.pi*|a| * y) := by rw [hp]
    _ = _ := by ring

end DirichletWeylBound.EisensteinNonzeroKernel
