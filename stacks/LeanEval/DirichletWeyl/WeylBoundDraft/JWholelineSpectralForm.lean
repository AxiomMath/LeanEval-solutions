module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JDifferenceSpectralForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JWholelineSpectralForm
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ComplexConjugate

lemma integrable_square (F : Hspec) (f : ℝ→ℂ)
    (hF : (F : Positive→ℂ)=ᵐ[spectral] fun t => f t) :
    IntegrableOn (fun t => t*Real.sinh (Real.pi*t)*‖f t‖^2) (Ioi 0) := by
  have hm : MemLp (fun t : Positive => f t) 2 spectral := (Lp.memLp F).ae_eq hF
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hh := (integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t => ‖f t‖^2)).mp hi
  have hp : (2/Real.pi^2:ℝ)≠0 := by positivity
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp) _).mp
  simpa only [IntegrableOn,spectralWeight,smul_eq_mul,mul_assoc] using hh

def kernel (f g : ℝ→ℂ) (x t : ℝ) : ℂ := (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*f t*conj (g t)

/-- Absolute full-line convergence uses local continuity at zero and the weighted L² bound at
infinity. It does not assert boundedness of an individual J/sinh multiplier. -/
theorem integrable_kernel (F G : Hspec) (f g : ℝ→ℂ) (hf : Continuous f) (hg : Continuous g)
    (hef : Function.Even f) (heg : Function.Even g)
    (hF : (F : Positive→ℂ)=ᵐ[spectral] fun t => f t)
    (hG : (G : Positive→ℂ)=ᵐ[spectral] fun t => g t) {x : ℝ} (hx : 0<x) :
    Integrable (kernel f g x) := by
  have hi := EvenCoshProductL1.integrable f g hf hg hef heg (integrable_square F f hF) (integrable_square G g hG)
  have hc : Continuous (kernel f g x) := by
    unfold kernel
    exact ((continuous_ofReal.mul ((BesselJ.continuous_J_imaginary hx).comp (by fun_prop))).mul hf).mul hg.star
  apply (hi.const_mul (Real.sqrt 2)).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  have hb := BesselJ.norm_J_two_imaginary_div_cosh_le t hx
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)] at hb
  have hj := (div_le_iff₀ (Real.cosh_pos (Real.pi*t))).mp hb
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_conj]
  calc
    _ ≤ |t| *(Real.sqrt 2*Real.cosh (Real.pi*t))*‖f t‖*‖g t‖ := by gcongr
    _ = _ := by ring

lemma full_eq_half (f g : ℝ→ℂ) (hef : Function.Even f) (heg : Function.Even g) (x : ℝ)
    (hi : Integrable (kernel f g x)) :
    (∫t : ℝ,kernel f g x t)=∫t : ℝ in Ioi 0,
      (t:ℂ)*JDifferenceSmoothing.difference x t*f t*conj (g t) := by
  have he (t : ℝ) : (t:ℂ)*JDifferenceSmoothing.difference x t*f t*conj (g t)=
      kernel f g x t+kernel f g x (-t) := by
    simp only [kernel,JDifferenceSmoothing.difference,hef t,heg t,ofReal_neg]
    have hn : I*((2*(-t):ℝ):ℂ)=-(I*((2*t:ℝ):ℂ)) := by push_cast; ring
    rw [hn]
    ring
  have hn := integral_comp_neg_Ioi 0 (kernel f g x)
  simp only [neg_zero] at hn
  have h := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn,←integral_add hi.integrableOn hi.comp_neg.integrableOn] at h
  simpa only [←he] using h.symm

end DirichletWeylBound.JWholelineSpectralForm
