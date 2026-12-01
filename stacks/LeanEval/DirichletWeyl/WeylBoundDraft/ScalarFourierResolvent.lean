module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierLogLaplacian
public import Mathlib.Analysis.Fourier.LpSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScalarFourierResolvent
open Complex MeasureTheory FourierTransform FourierLogLaplacian
open scoped FourierTransform

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def frequency (c t : ℝ) : ℝ := c+(2*Real.pi*t)^2

def symbol (c t : ℝ) : ℂ := ((frequency c t)⁻¹:ℝ)

lemma frequency_pos {c : ℝ} (hc : 0<c) (t : ℝ) : 0<frequency c t :=
  add_pos_of_pos_of_nonneg hc (sq_nonneg _)

lemma continuous_symbol {c : ℝ} (hc : 0<c) : Continuous (symbol c) :=
  Complex.continuous_ofReal.comp ((by unfold frequency; fun_prop : Continuous (frequency c)).inv₀
    (fun t => (frequency_pos hc t).ne'))

lemma norm_symbol {c : ℝ} (hc : 0<c) (t : ℝ) : ‖symbol c t‖≤c⁻¹ := by
  rw [symbol,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (frequency_pos hc t))]
  exact inv_anti₀ hc (le_add_of_nonneg_right (sq_nonneg _))

/-- Actual multiplication by the positive reciprocal spectral symbol. -/
def multiplier (c : ℝ) (hc : 0<c) : H →L[ℂ] H :=
  BoundedL2Multiplier.operator volume (symbol c) (continuous_symbol hc).aestronglyMeasurable
    (inv_nonneg.mpr hc.le) (norm_symbol hc)

lemma multiplier_ae (c : ℝ) (hc : 0<c) (F : H) :
    (multiplier c hc F : ℝ→ℂ)=ᵐ[volume] fun t => symbol c t*F t :=
  BoundedL2Multiplier.operator_ae _ _ _ _ _ F

/-- Mathlib's genuine L² Plancherel equivalence. -/
def transform : H ≃ₗᵢ[ℂ] H := Lp.fourierTransformₗᵢ ℝ ℂ

lemma transform_apply (F : H) : transform F=𝓕 F := rfl

/-- The actual bounded scalar resolvent of -d²+c on L²(ℝ). -/
def resolvent (c : ℝ) (hc : 0<c) : H →L[ℂ] H :=
  transform.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((multiplier c hc).comp transform.toContinuousLinearEquiv.toContinuousLinearMap)

lemma transform_resolvent (c : ℝ) (hc : 0<c) (F : H) :
    transform (resolvent c hc F)=multiplier c hc (transform F) := by
  change transform (transform.symm (multiplier c hc (transform F)))=_
  exact transform.apply_symm_apply _

lemma norm_resolvent_apply (c : ℝ) (hc : 0<c) (F : H) :
    ‖resolvent c hc F‖≤c⁻¹*‖F‖ := by
  change ‖transform.symm (multiplier c hc (transform F))‖≤_
  rw [transform.symm.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    have hn := BoundedL2Multiplier.norm_operator volume (symbol c)
      (continuous_symbol hc).aestronglyMeasurable (inv_nonneg.mpr hc.le) (norm_symbol hc)
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq
      (congrArg (fun a => c⁻¹*a) (transform.norm_map F)))

/-- The same scalar differential expression on actual Schwartz functions. -/
def shift (c : ℝ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  lap f+((c:ℂ)-1/4) • f

lemma shift_apply (c : ℝ) (f : SchwartzMap ℝ ℂ) (r : ℝ) :
    shift c f r = -deriv (deriv f) r+(c:ℂ)*f r := by
  simp only [shift,add_apply,smul_apply,smul_eq_mul,lap_apply]
  ring

lemma fourier_shift (c : ℝ) (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    (𝓕 (shift c f)) t=(frequency c t:ℂ)*(𝓕 f) t := by
  have he : 𝓕 (shift c f)=𝓕 (lap f)+((c:ℂ)-1/4) • 𝓕 f := by
    exact (SchwartzMap.fourierTransformCLM ℂ).map_add _ _ |>.trans (by
      simp only [map_smul,SchwartzMap.fourierTransformCLM_apply])
  rw [he]
  simp only [add_apply,smul_apply,smul_eq_mul,fourier_lap,frequency]
  push_cast
  ring

/-- The true bounded Fourier resolvent inverts the scalar differential expression on every Schwartz test. -/
theorem resolvent_shift (c : ℝ) (hc : 0<c) (f : SchwartzMap ℝ ℂ) :
    resolvent c hc ((shift c f).toLp 2 volume)=f.toLp 2 volume := by
  apply transform.injective
  rw [transform_resolvent,transform_apply,transform_apply,SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [multiplier_ae c hc ((𝓕 (shift c f)).toLp 2 volume),
    (𝓕 (shift c f)).coeFn_toLp 2 volume,(𝓕 f).coeFn_toLp 2 volume] with t hm hs hf
  rw [hm,hs,hf,fourier_shift,symbol,Complex.ofReal_inv,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (frequency_pos hc t).ne'),one_mul]

end DirichletWeylBound.ScalarFourierResolvent
