module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedHDual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HSeriesMellin

open Complex Real MeasureTheory ProductMellin GlobalHSeries CompleteCharacterSumH
open scoped ContDiff

abbrev Space := ProductMellin.Space 4

/-- The fourth coordinate is the genuine positive complementary modulus r. -/
def point (v : Index) : Space := WithLp.toLp 2 ![(v.1.1.val:ℝ),v.1.2.val,v.2.1.val,v.2.2.val]

theorem point_positive (v : Index) : point v ∈ positive := by
  intro i
  fin_cases i
  · change (0:ℝ) < v.1.1.val
    exact_mod_cast v.1.1.property
  · change (0:ℝ) < v.1.2.val
    exact_mod_cast v.1.2.property
  · change (0:ℝ) < v.2.1.val
    exact_mod_cast v.2.1.property
  · change (0:ℝ) < v.2.2.val
    exact_mod_cast v.2.2.property

theorem point_powerWeight (v : Index) (s : Fin 4 → ℂ) :
    (∏ i, (point v i : ℂ)^(-s i)) = powerWeight s v := by
  rw [Fin.prod_univ_four]
  simp [point,powerWeight]

variable {q : ℕ} [NeZero q]

def coefficient (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (v : Index) : ℂ :=
  if v.1.1.val.Coprime v.2.2.val then
    H χ v.1.1.val v.1.2.val ((v.2.1.val : ZMod q)*(w : ZMod q)) v.2.2.val else 0

def weightedTerm (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (f : Space → ℂ) (v : Index) : ℂ :=
  coefficient χ w v * f (point v)

theorem term_eq (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (s : Fin 4 → ℂ) (v : Index) :
    SignedHSeries.term χ w s v = coefficient χ w v*powerWeight s v := by
  unfold SignedHSeries.term coefficient
  split_ifs <;> simp

theorem term_vertical (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (σ : Fin 4 → ℝ) (t : Space) (v : Index) :
    SignedHSeries.term χ w (verticalLine σ t) v =
      (coefficient χ w v*inverseWeight σ (point v))*inversePhase (point v) t := by
  rw [term_eq,← point_powerWeight,← inverseWeight_mul_phase σ (point_positive v)]
  ring

theorem norm_term_vertical (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (σ : Fin 4 → ℝ) (t : Space) (v : Index) :
    ‖SignedHSeries.term χ w (verticalLine σ t) v‖ =
      ‖SignedHSeries.term χ w (fun i => (σ i : ℂ)) v‖ := by
  simp only [term_eq,norm_mul,norm_powerWeight,realWeight,verticalLine,Complex.add_re,
    Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]

/-- Absolute convergence of every single four-dimensional inverse-Mellin term. -/
theorem integrable_term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (v : Index) :
    Integrable (fun t : Space => verticalSpectrum f σ t * SignedHSeries.term χ w (verticalLine σ t) v) := by
  have h := (integrable_inverse_integrand hf ha hs σ (point v)).const_mul (coefficient χ w v*inverseWeight σ (point v))
  convert h using 1
  funext t
  rw [term_vertical]
  ring

/-- The sum of integrated absolute values is finite on every initial line sigma_i>1. -/
theorem summable_integral_norm (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (_hf : ContDiff ℝ ∞ f)
    (_ha : ∀ i, 0 < a i) (_hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Summable (fun v : Index => ∫ t : Space,
      ‖verticalSpectrum f σ t * SignedHSeries.term χ w (verticalLine σ t) v‖) := by
  have h := (SignedHSeries.summable_norm_term χ w (fun i => (σ i : ℂ)) hσ).mul_left
    (∫ t : Space, ‖verticalSpectrum f σ t‖)
  simpa only [norm_mul,norm_term_vertical,integral_mul_const] using h

/-- Exact pointwise inverse Mellin identity with the H coefficient and correct normalization. -/
theorem weightedTerm_integral (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (v : Index) :
    weightedTerm χ w f v = ((2*π:ℝ)^4 : ℂ)⁻¹ *
      ∫ t : Space, verticalSpectrum f σ t * SignedHSeries.term χ w (verticalLine σ t) v := by
  rw [weightedTerm,inversion_separated hf ha hs σ (point_positive v)]
  simp only [point_powerWeight,term_eq]
  rw [mul_left_comm,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  ring

/-- Genuine absolute summability of the actual smoothed H series. -/
theorem summable_norm_weightedTerm (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) : Summable (fun v => ‖weightedTerm χ w f v‖) := by
  have h := (summable_integral_norm χ w hf ha hs σ hσ).of_nonneg_of_le
    (fun v => norm_nonneg (∫ t : Space, verticalSpectrum f σ t * SignedHSeries.term χ w (verticalLine σ t) v))
    (fun v => norm_integral_le_integral_norm _)
  simpa only [weightedTerm_integral χ w hf ha hs σ,norm_mul] using h.mul_left ‖((2*π:ℝ)^4 : ℂ)⁻¹‖

/-- Initial-line Mellin separation of the literal four-variable H series, with all swaps proved. -/
theorem weighted_sum_eq_integral_Z (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    (∑' v : Index, weightedTerm χ w f v) = ((2*π:ℝ)^4 : ℂ)⁻¹ *
      ∫ t : Space, verticalSpectrum f σ t * SignedHSeries.Z χ w (verticalLine σ t) := by
  simp only [weightedTerm_integral χ w hf ha hs σ,tsum_mul_left]
  rw [integral_tsum_of_summable_integral_norm (integrable_term χ w hf ha hs σ)
    (summable_integral_norm χ w hf ha hs σ hσ)]
  simp only [tsum_mul_left,SignedHSeries.Z]

/-- Actual initial-line H/Mellin bridge to the finite character expression, including the
principal term and exact unit/sign factor. No contour shift or prime-field bound is assumed. -/
theorem weighted_sum_eq_principal_nonprincipal (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    (∑' v : Index, weightedTerm χ w f v) = ((2*π:ℝ)^4 : ℂ)⁻¹ *
      ∫ t : Space, verticalSpectrum f σ t *
        (DualAllPrimes.principal χ (verticalLine σ t) + SignedHDual.nonprincipal χ w (verticalLine σ t)) := by
  rw [weighted_sum_eq_integral_Z χ w hf ha hs σ hσ]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [SignedHDual.Z_eq χ w _ (by intro i; simpa [verticalLine] using hσ i)]

/-- The full four-dimensional integral is absolutely integrable; the identity does not rely
on any default value for a divergent Bochner integral. -/
theorem integrable_Z_product (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Integrable (fun t : Space => verticalSpectrum f σ t * SignedHSeries.Z χ w (verticalLine σ t)) := by
  have hm : AEStronglyMeasurable
      (fun t : Space => verticalSpectrum f σ t * SignedHSeries.Z χ w (verticalLine σ t)) := by
    have h := AEStronglyMeasurable.tsum (L := SummationFilter.unconditional Index) (fun v => (integrable_term χ w hf ha hs σ v).aestronglyMeasurable)
    simpa only [SignedHSeries.Z,tsum_mul_left] using h
  let M : ℝ := ∑' v : Index, ‖SignedHSeries.term χ w (fun i => (σ i : ℂ)) v‖
  apply ((integrable_verticalSpectrum hf ha hs σ).norm.mul_const M).mono' hm
  filter_upwards [] with t
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖SignedHSeries.Z χ w (verticalLine σ t)‖ ≤ ∑' v, ‖SignedHSeries.term χ w (verticalLine σ t) v‖ :=
      norm_tsum_le_tsum_norm (SignedHSeries.summable_norm_term χ w _ (by intro i; simpa [verticalLine] using hσ i))
    _ = M := by simp only [norm_term_vertical,M]

/-- The actual continued finite-character expression is integrable on the initial Mellin line. -/
theorem integrable_principal_nonprincipal (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {f : Space → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) :
    Integrable (fun t : Space => verticalSpectrum f σ t *
      (DualAllPrimes.principal χ (verticalLine σ t) + SignedHDual.nonprincipal χ w (verticalLine σ t))) := by
  apply (integrable_Z_product χ w hf ha hs σ hσ).congr
  filter_upwards [] with t
  rw [SignedHDual.Z_eq χ w _ (by intro i; simpa [verticalLine] using hσ i)]

end DirichletWeylBound.HSeriesMellin
