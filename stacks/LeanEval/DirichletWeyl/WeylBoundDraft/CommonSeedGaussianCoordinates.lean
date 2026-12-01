module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedUniversalKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinLine
import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSquareSubstitution
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonSeedGaussianCoordinates
open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- The true geometric kernel after the substitution z=X²y/(v²+y²), before the Jacobian 1/(2z). -/
def squared (φ ψ : ℝ → ℂ) (p y v z : ℝ) : ℂ :=
  (Real.exp (-p*z*(v^2+y^2)/y):ℂ)*φ y*conj (ψ z)*
    Complex.exp (2*Real.pi*I*((v+z*v/y:ℝ):ℂ))/(y:ℂ)^2

lemma scale_pos {y : ℝ} (hy : 0<y) (v : ℝ) : 0<y/(v^2+y^2) :=
  div_pos hy (by nlinarith [sq_nonneg v])

/-- This pointwise identity retains the literal conjugated phase in the original U kernel. -/
lemma coordinate_identity (φ ψ : ℝ → ℂ) (p X v : ℝ) {y : ℝ} (hy : 0<y) :
    (Real.exp (-p*X^2):ℂ)*CommonSeedUniversalKernel.integrand φ ψ X y v=
      squared φ ψ p y v (y/(v^2+y^2)*X^2) := by
  have hd : v^2+y^2≠0 := ne_of_gt (by nlinarith [sq_nonneg v])
  have hyc := Complex.ofReal_ne_zero.mpr hy.ne'
  have hdc : (v:ℂ)^2+(y:ℂ)^2≠0 := by exact_mod_cast hd
  have harg : y/(v^2+y^2)*X^2=X^2*y/(v^2+y^2) := by ring
  have hgauss : -p*(y/(v^2+y^2)*X^2)*(v^2+y^2)/y=-p*X^2 := by field_simp <;> ring
  have hphase : Complex.exp (2*Real.pi*I*((v+(y/(v^2+y^2)*X^2)*v/y:ℝ):ℂ))=
      conj (Complex.exp (2*Real.pi*I*((-v-X^2*v/(v^2+y^2):ℝ):ℂ))) := by
    rw [←Complex.exp_conj]
    congr 1
    simp only [map_mul,map_ofNat,conj_ofReal,conj_I]
    push_cast
    field_simp [hyc,hdc] <;> ring
  unfold squared CommonSeedUniversalKernel.integrand
  rw [hgauss,hphase,harg,map_mul]
  ring

/-- Actual positive-X absolute integrability is equivalent to the square-substituted integral. -/
theorem integrable_X_iff (φ ψ : ℝ → ℂ) (p v : ℝ) {y : ℝ} (hy : 0<y) :
    IntegrableOn (fun X : ℝ => (Real.exp (-p*X^2):ℂ)*
      CommonSeedUniversalKernel.integrand φ ψ X y v/(X:ℂ)) (Ioi 0) ↔
    IntegrableOn (fun z : ℝ => squared φ ψ p y v z/(z:ℂ)) (Ioi 0) := by
  simp_rw [coordinate_identity φ ψ p _ v hy]
  exact PositiveSquareSubstitution.integrable_iff (scale_pos hy v) _

/-- Exact Gaussian square substitution for the actual geometric integrand. -/
theorem integral_X (φ ψ : ℝ → ℂ) (p v : ℝ) {y : ℝ} (hy : 0<y) :
    (∫X : ℝ in Ioi 0, (Real.exp (-p*X^2):ℂ)*CommonSeedUniversalKernel.integrand φ ψ X y v/(X:ℂ))=
      (1/2:ℂ)*∫z : ℝ in Ioi 0, squared φ ψ p y v z/(z:ℂ) := by
  simp_rw [coordinate_identity φ ψ p _ v hy]
  exact PositiveSquareSubstitution.integral (scale_pos hy v) _

/-- The norm is transported with the same Jacobian, so the subsequent triple Fubini is justified. -/
theorem integral_norm_X (φ ψ : ℝ → ℂ) (p v : ℝ) {y : ℝ} (hy : 0<y) :
    (∫X : ℝ in Ioi 0, ‖(Real.exp (-p*X^2):ℂ)*CommonSeedUniversalKernel.integrand φ ψ X y v/(X:ℂ)‖)=
      (1/2:ℝ)*∫z : ℝ in Ioi 0, ‖squared φ ψ p y v z/(z:ℂ)‖ := by
  simp_rw [coordinate_identity φ ψ p _ v hy]
  exact PositiveSquareSubstitution.integral_norm (scale_pos hy v) _

lemma squared_gaussian (φ ψ : ℝ → ℂ) (p v z : ℝ) {y : ℝ} (hy : 0<y) :
    squared φ ψ p y v z=
      (φ y*conj (ψ z)/(y:ℂ)^2)*(Real.exp (-p*y*z):ℂ)*
        GaussianMellin.exponential (p*z/y) (2*Real.pi*(1+z/y)) (GaussianMellin.line 0 v) := by
  have hy0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold squared GaussianMellin.exponential
  rw [GaussianMellin.quadratic]
  simp only [Complex.ofReal_zero,mul_zero,add_zero,zero_add,zero_pow (by norm_num : 2≠0),Complex.ofReal_exp]
  rw [show (φ y*conj (ψ z)/(y:ℂ)^2)*Complex.exp ((-p*y*z:ℝ):ℂ)*
      Complex.exp (-((p*z/y:ℝ):ℂ)*(v:ℂ)^2+(I*((2*Real.pi*(1+z/y):ℝ):ℂ))*(v:ℂ))=
      (φ y*conj (ψ z)/(y:ℂ)^2)*
        (Complex.exp ((-p*y*z:ℝ):ℂ)*Complex.exp (-((p*z/y:ℝ):ℂ)*(v:ℂ)^2+
          (I*((2*Real.pi*(1+z/y):ℝ):ℂ))*(v:ℂ))) by ring,
    ←Complex.exp_add]
  have he : ((-p*z*(v^2+y^2)/y:ℝ):ℂ)+2*Real.pi*I*((v+z*v/y:ℝ):ℂ)=
      ((-p*y*z:ℝ):ℂ)+(-((p*z/y:ℝ):ℂ)*(v:ℂ)^2+
        (I*((2*Real.pi*(1+z/y):ℝ):ℂ))*(v:ℂ)) := by
    push_cast
    field_simp [hy0] <;> ring
  calc
    _=(φ y*conj (ψ z)/(y:ℂ)^2)*
        (Complex.exp ((-p*z*(v^2+y^2)/y:ℝ):ℂ)*Complex.exp (2*Real.pi*I*((v+z*v/y:ℝ):ℂ))) := by ring
    _=_ := by rw [←Complex.exp_add,he]

/-- The remaining horizontal variable is genuinely Gaussian-integrable. -/
theorem integrable_v (φ ψ : ℝ → ℂ) {p y z : ℝ} (hp : 0<p) (hy : 0<y) (hz : 0<z) :
    Integrable (fun v : ℝ => squared φ ψ p y v z) := by
  simp_rw [squared_gaussian φ ψ p _ z hy]
  exact (GaussianMellin.integrable_exponential (div_pos (mul_pos hp hz) hy) 0 _).const_mul _

/-- Exact Gaussian horizontal integration, with the original geometric phase and constants. -/
theorem integral_v (φ ψ : ℝ → ℂ) {p y z : ℝ} (hp : 0<p) (hy : 0<y) (hz : 0<z) :
    (∫v : ℝ, squared φ ψ p y v z)=
      (φ y*conj (ψ z)/(y:ℂ)^2)*(Real.exp (-p*y*z):ℂ)*
        ((Real.sqrt (Real.pi/(p*z/y))*Real.exp (-(2*Real.pi*(1+z/y))^2/(4*(p*z/y))):ℝ):ℂ) := by
  simp_rw [squared_gaussian φ ψ p _ z hy]
  rw [integral_const_mul,GaussianMellin.integral_exponential (div_pos (mul_pos hp hz) hy)]

end DirichletWeylBound.CommonSeedGaussianCoordinates
