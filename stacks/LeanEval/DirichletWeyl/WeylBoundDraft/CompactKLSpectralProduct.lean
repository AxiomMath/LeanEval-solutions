module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenCoshProductL1
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselJ

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactKLSpectralProduct
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ComplexConjugate

/-- Actual compact-spatial KL transform at every real spectral order. -/
def forward (f : core) (t : ℝ) : ℂ := KLIntegrableForward.raw f.val t

lemma continuous_forward (f : core) : Continuous (forward f) :=
  KLIntegrableForward.continuous_raw (continuous f) (KLCompactForward.integrable_majorant f)

lemma forward_even (f : core) (t : ℝ) : forward f (-t)=forward f t := by
  simp only [forward,KLIntegrableForward.raw,Complex.ofReal_neg,mul_neg,BesselK.K_neg_order]

/-- The actual adjoint theorem produces square-integrability, without a spectral decay premise. -/
lemma integrable_square (f : core) :
    IntegrableOn (fun t => t*Real.sinh (Real.pi*t)*‖forward f t‖^2) (Ioi 0) := by
  have h : Integrable (fun t : Positive => ‖forward f t‖^2) spectral :=
    (memLp_two_iff_integrable_sq_norm (KLCompactForward.measurable_raw f).aestronglyMeasurable).mp
      (KLHilbertAdjoint.memLp_forward f)
  have hh := (integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t => ‖forward f t‖^2)).mp h
  have hp : (2/Real.pi^2:ℝ)≠0 := by positivity
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp) _).mp
  simpa only [IntegrableOn,spectralWeight,smul_eq_mul,mul_assoc] using hh

/-- The product of two actual compact KL transforms has the full cosh-weighted first moment. -/
theorem integrable_product (f g : core) :
    Integrable (fun t => |t| *Real.cosh (Real.pi*t)*‖forward f t‖*‖forward g t‖) :=
  EvenCoshProductL1.integrable _ _ (continuous_forward f) (continuous_forward g)
    (forward_even f) (forward_even g) (integrable_square f) (integrable_square g)

/-- Literal full-line tri-Bessel spectral expression for two compact spatial tests. -/
def kernel (f g : core) (x t : ℝ) : ℂ :=
  (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*forward f t*conj (forward g t)

/-- Full absolute convergence of the proposed spectral side follows from actual KL Bessel bounds. -/
theorem integrable_kernel (f g : core) {x : ℝ} (hx : 0<x) : Integrable (kernel f g x) := by
  have hc : Continuous (kernel f g x) := by
    unfold kernel
    exact ((continuous_ofReal.mul ((BesselJ.continuous_J_imaginary hx).comp (by fun_prop))).mul
      (continuous_forward f)).mul (continuous_forward g).star
  apply ((integrable_product f g).const_mul (Real.sqrt 2)).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  have hb := BesselJ.norm_J_two_imaginary_div_cosh_le t hx
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)] at hb
  have hj := (div_le_iff₀ (Real.cosh_pos (Real.pi*t))).mp hb
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_conj]
  calc
    _ ≤ |t| *(Real.sqrt 2*Real.cosh (Real.pi*t))*‖forward f t‖*‖forward g t‖ := by gcongr
    _ = _ := by ring

end DirichletWeylBound.CompactKLSpectralProduct
