module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianMellin
open Complex MeasureTheory Set

@[expose] def line (c v : ℝ) : ℂ := (c:ℂ)+I*v
@[expose] def exponential (a u : ℝ) (z : ℂ) : ℂ := exp ((a:ℂ)*z^2+(u:ℂ)*z)
@[expose] def density (a u : ℝ) : ℝ := (2*Real.pi)⁻¹*Real.sqrt (Real.pi/a)*Real.exp (-u^2/(4*a))

lemma quadratic (a c u v : ℝ) :
    (a:ℂ)*line c v^2+(u:ℂ)*line c v =
      -(a:ℂ)*(v:ℂ)^2+(I*(2*a*c+u))*(v:ℂ)+((a:ℂ)*c^2+u*c) := by
  unfold line
  ring_nf
  simp [I_sq]
  ring

lemma integrable_exponential {a : ℝ} (ha : 0<a) (c u : ℝ) :
    Integrable (fun v : ℝ => exponential a u (line c v)) := by
  simp only [exponential,quadratic]
  exact integrable_cexp_quadratic (by simpa using ha) _ _

lemma norm_exponential (a c u v : ℝ) :
    ‖exponential a u (line c v)‖=Real.exp (a*c^2+u*c)*Real.exp (-a*v^2) := by
  rw [exponential,norm_exp,← Real.exp_add]
  congr 1
  simp [line,pow_two]
  ring

lemma integral_exponential {a : ℝ} (ha : 0<a) (c u : ℝ) :
    (∫ v : ℝ, exponential a u (line c v))=
      ((Real.sqrt (Real.pi/a)*Real.exp (-u^2/(4*a)):ℝ):ℂ) := by
  simp only [exponential,quadratic]
  rw [integral_cexp_quadratic (show (-(a:ℂ)).re<0 by simpa using (neg_lt_zero.mpr ha)),neg_neg]
  have he : ((a:ℂ)*c^2+u*c)-(I*(2*a*c+u))^2/(4* -(a:ℂ))=
      ((-u^2/(4*a):ℝ):ℂ) := by
    push_cast
    rw [mul_pow,I_sq]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    ring
  rw [he,← ofReal_exp,ofReal_mul]
  congr 1
  rw [Real.sqrt_eq_rpow,ofReal_cpow (by positivity)]
  norm_num

lemma density_nonneg (a u : ℝ) : 0≤density a u := by unfold density; positivity

lemma integrable_density {a : ℝ} (ha : 0<a) : Integrable (density a) := by
  unfold density
  simp_rw [show ∀ u : ℝ, -u^2/(4*a)=-(1/(4*a))*u^2 by intro u; ring]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma integral_density {a : ℝ} (ha : 0<a) : (∫ u : ℝ, density a u)=1 := by
  unfold density
  simp_rw [show ∀ u : ℝ, -u^2/(4*a)=-(1/(4*a))*u^2 by intro u; ring]
  rw [integral_const_mul,integral_gaussian,mul_assoc,← Real.sqrt_mul (by positivity)]
  have he : Real.pi/a*(Real.pi/(1/(4*a)))=(2*Real.pi)^2 := by field_simp [ha.ne']; ring
  rw [he,Real.sqrt_sq (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

end DirichletWeylBound.GaussianMellin
