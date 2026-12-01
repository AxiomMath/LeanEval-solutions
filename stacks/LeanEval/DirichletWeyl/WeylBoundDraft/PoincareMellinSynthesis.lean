module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactScalarMellinDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PoincareMellinSynthesis
open Complex Real MeasureTheory Set PoincareSeries NonholomorphicEisenstein
open scoped ContDiff

def weight (φ : ℝ → ℂ) (c t : ℝ) : ℂ := mellin φ (-((c : ℂ) + I * t))

lemma integrable_weight (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (c : ℝ) : Integrable (weight φ c) := by
  have h := (CompactScalarMellinDecay.integrable_vertical hφ ha hs (-c)).comp_neg
  convert h using 1
  funext t
  unfold weight
  congr 1
  push_cast
  ring

lemma continuous_weight (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (c : ℝ) : Continuous (weight φ c) :=
  (CompactScalarMellin.differentiable hφ ha hs).continuous.comp (by fun_prop)

lemma norm_summand_vertical {q : ℕ} (χ : DirichletCharacter ℂ q) (c t : ℝ)
    (u : LeftCoset q) (z : UpperHalfPlane) :
    ‖summand χ ((c : ℂ) + I * t) u z‖ = ‖summand χ (c : ℂ) u z‖ := by
  simp only [norm_summand, add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, add_zero]

lemma integrable_weight_summand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (c : ℝ) (u : LeftCoset q) (z : UpperHalfPlane) :
    Integrable (fun t : ℝ => weight φ c t * summand χ ((c : ℂ) + I * t) u z) := by
  have he : Continuous (fun t : ℝ => summand χ ((c : ℂ) + I * t) u z) := by
    change Continuous ((fun p : UpperHalfPlane × ℂ => summand χ p.2 u p.1) ∘
      (fun t : ℝ => (z, (c : ℂ) + I * t)))
    apply (NonholomorphicEisenstein.continuous_summand χ u).comp
    fun_prop
  have hc := (continuous_weight φ hφ.continuous ha hs c).mul he
  apply ((integrable_weight φ hφ ha hs c).norm.mul_const ‖summand χ (c : ℂ) u z‖).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by dsimp only [Pi.mul_apply]; rw [norm_mul, norm_summand_vertical])

lemma summable_integral_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) (c : ℝ) (hc : 1 < c) (z : UpperHalfPlane) :
    Summable (fun u : LeftCoset q => ∫ t : ℝ, ‖weight φ c t * summand χ ((c : ℂ) + I * t) u z‖) := by
  simp_rw [norm_mul, norm_summand_vertical, integral_mul_const]
  exact (summable_norm_summand χ (s := (c : ℂ)) (by simpa using hc) z).mul_left _

lemma term_inversion {q : ℕ} (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (c : ℝ) (u : LeftCoset q) (z : UpperHalfPlane) :
    term χ 0 φ u z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, weight φ c t * summand χ ((c : ℂ) + I * t) u z := by
  conv_lhs => rw [← (canonicalRepresentative_spec u).1, term_coset]
  simp only [matrixTerm, seed, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [CompactScalarMellinDecay.inversion hφ ha hs c ((canonicalRepresentative u).val • z).im_pos]
  simp_rw [summand_canonical]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by unfold weight; ring)

/-- Actual Poincare Mellin synthesis, with absolute coset/integral interchange on Re(s)>1. -/
lemma series_inversion {q : ℕ} (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (c : ℝ) (hc : 1 < c) (z : UpperHalfPlane) :
    PoincareSeries.series χ 0 φ z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, weight φ c t * eisenstein χ ((c : ℂ) + I * t) z := by
  let : Countable (LeftCoset q) := Function.Injective.countable (row_injective q)
  unfold PoincareSeries.series
  simp_rw [term_inversion χ φ hφ ha hs c]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
    (fun u => integrable_weight_summand χ φ hφ ha hs c u z) (summable_integral_norm χ φ c hc z)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by dsimp only; rw [eisenstein_eq_tsum, tsum_mul_left])

end DirichletWeylBound.PoincareMellinSynthesis
