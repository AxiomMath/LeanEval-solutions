module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JDifferenceSmoothing
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JDifferenceSpectralForm
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped Topology ComplexConjugate

/-- The combined multiplier for the exact positive spectral measure. -/
def multiplier (x t : ℝ) : ℂ := JDifferenceSmoothing.difference x t / (Real.sinh (Real.pi*t):ℂ)

lemma continuous_multiplier {x : ℝ} (hx : 0<x) :
    Continuous (fun t : Positive => multiplier x t) := by
  exact ((JDifferenceSmoothing.differentiable_difference hx).continuous.comp continuous_subtype_val).div
    (by fun_prop) (fun t => Complex.ofReal_ne_zero.mpr
      (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos t.property)).ne')

lemma bounded_multiplier {x : ℝ} (hx : 0<x) : ∃ C : ℝ, 0≤C ∧
    ∀t : Positive, ‖multiplier x t‖≤C := by
  obtain ⟨C,hC,hb⟩ := JDifferenceSmoothing.bound hx
  refine ⟨C,hC,fun t => ?_⟩
  rw [multiplier,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos t.property))]
  exact (div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos t.property))).mpr (hb t t.property)

def boundConstant {x : ℝ} (hx : 0<x) : ℝ := (bounded_multiplier hx).choose

lemma boundConstant_nonneg {x : ℝ} (hx : 0<x) : 0≤boundConstant hx :=
  (bounded_multiplier hx).choose_spec.1

lemma norm_multiplier {x : ℝ} (hx : 0<x) (t : Positive) : ‖multiplier x t‖≤boundConstant hx :=
  (bounded_multiplier hx).choose_spec.2 t

/-- Actual bounded multiplication on the original weighted spectral L² classes. -/
def operator {x : ℝ} (hx : 0<x) : Hspec →L[ℂ] Hspec :=
  BoundedL2Multiplier.operator spectral (fun t => multiplier x t)
    (continuous_multiplier hx).measurable.aestronglyMeasurable
    (boundConstant_nonneg hx) (norm_multiplier hx)

lemma operator_ae {x : ℝ} (hx : 0<x) (F : Hspec) :
    (operator hx F : Positive → ℂ)=ᵐ[spectral] fun t => multiplier x t*F t :=
  BoundedL2Multiplier.operator_ae _ _ _ _ _ F

/-- Linear in the first input and conjugate-linear in the second. -/
def form {x : ℝ} (hx : 0<x) (F G : Hspec) : ℂ := inner ℂ G (operator hx F)

lemma continuous_form {x : ℝ} (hx : 0<x) : Continuous (fun p : Hspec×Hspec => form hx p.1 p.2) := by
  exact continuous_snd.inner ((operator hx).continuous.comp continuous_fst)

lemma norm_form {x : ℝ} (hx : 0<x) (F G : Hspec) :
    ‖form hx F G‖≤boundConstant hx*‖F‖*‖G‖ := by
  apply (norm_inner_le_norm G (operator hx F)).trans
  have h : ‖operator hx F‖≤boundConstant hx*‖F‖ :=
    BoundedL2Multiplier.norm_value spectral (fun t => multiplier x t)
      (continuous_multiplier hx).measurable.aestronglyMeasurable (boundConstant_nonneg hx) (norm_multiplier hx) F
  calc ‖G‖*‖operator hx F‖≤‖G‖*(boundConstant hx*‖F‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
       _ = _ := by ring

lemma form_eq_integral {x : ℝ} (hx : 0<x) (F G : Hspec) :
    form hx F G=∫t : Positive,multiplier x t*F t*conj (G t) ∂spectral := by
  rw [form,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [operator_ae hx F] with t ht
  rw [ht,RCLike.inner_apply]

lemma integrable_product {x : ℝ} (hx : 0<x) (F G : Hspec) :
    Integrable (fun t : Positive => multiplier x t*F t*conj (G t)) spectral := by
  apply (L2.integrable_inner G (operator hx F)).congr
  filter_upwards [operator_ae hx F] with t ht
  rw [ht,RCLike.inner_apply]

lemma weight_mul {x t : ℝ} (ht : 0<t) (a b : ℂ) :
    spectralWeight t • (multiplier x t*a*conj b) =
      (2/(Real.pi:ℂ)^2) * ((t:ℂ)*JDifferenceSmoothing.difference x t*a*conj b) := by
  have hs : (Real.sinh (Real.pi*t):ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).ne'
  simp only [spectralWeight,multiplier,Complex.real_smul,ofReal_mul,ofReal_div,ofReal_pow,ofReal_ofNat]
  field_simp

lemma integrable_positive {x : ℝ} (hx : 0<x) (F G : Hspec) (f g : ℝ→ℂ)
    (hF : (F : Positive→ℂ)=ᵐ[spectral] fun t => f t)
    (hG : (G : Positive→ℂ)=ᵐ[spectral] fun t => g t) :
    IntegrableOn (fun t : ℝ => (t:ℂ)*JDifferenceSmoothing.difference x t*f t*conj (g t)) (Ioi 0) := by
  have hi : Integrable (fun t : Positive => multiplier x t*f t*conj (g t)) spectral := by
    apply (integrable_product hx F G).congr
    filter_upwards [hF,hG] with t ht hu
    rw [ht,hu]
  have hw := (integrable_weighted continuous_spectralWeight
    (fun t => (spectralWeight_pos t).le) (fun t => multiplier x t*f t*conj (g t))).mp hi
  apply (hw.const_mul ((Real.pi:ℂ)^2/2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [weight_mul ht]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The exact normalization is retained when passing from spectral measure to Lebesgue measure. -/
lemma form_eq_positive {x : ℝ} (hx : 0<x) (F G : Hspec) (f g : ℝ→ℂ)
    (hF : (F : Positive→ℂ)=ᵐ[spectral] fun t => f t)
    (hG : (G : Positive→ℂ)=ᵐ[spectral] fun t => g t) :
    form hx F G=(2/(Real.pi:ℂ)^2) *
      ∫t : ℝ in Ioi 0,(t:ℂ)*JDifferenceSmoothing.difference x t*f t*conj (g t) := by
  rw [form_eq_integral]
  calc
    _ = ∫t : Positive,multiplier x t*f t*conj (g t) ∂spectral := by
      apply integral_congr_ae
      filter_upwards [hF,hG] with t ht hu
      rw [ht,hu]
    _ = ∫t : ℝ in Ioi 0,spectralWeight t • (multiplier x t*f t*conj (g t)) :=
      integral_spectral (fun t : ℝ => multiplier x t*f t*conj (g t))
    _ = _ := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => weight_mul ht _ _)

lemma tendsto_form {x : ℝ} (hx : 0<x) {F G : ℕ→Hspec} {f g : Hspec}
    (hF : Filter.Tendsto F Filter.atTop (𝓝 f)) (hG : Filter.Tendsto G Filter.atTop (𝓝 g)) :
    Filter.Tendsto (fun n => form hx (F n) (G n)) Filter.atTop (𝓝 (form hx f g)) :=
  hG.inner ((operator hx).continuous.continuousAt.tendsto.comp hF)

end DirichletWeylBound.JDifferenceSpectralForm
