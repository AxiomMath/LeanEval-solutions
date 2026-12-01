module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspExplicitAFEBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFEConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFEConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspInfiniteAFEDensity
open Classical Complex MeasureTheory AllCuspExplicitAFEGram AllCuspExplicitAFEBounds
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual original cubic factor four and arithmetic denominator are retained. -/
def lowTerm (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  InfiniteWeightedAFEConvergence.coefficient p*lowEvenDensity χ T p t

/-- The literal full arithmetic series of actual all-cusp continuous densities. -/
def low (T : ℝ) (t : ℝ) : ℂ := ∑'p,lowTerm χ T p t

/-- The actual original cubic factor four and arithmetic denominator are retained. -/
def shortTerm (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  InfiniteWeightedShortAFEConvergence.coefficient p*shortEvenDensity χ T Δ p t

/-- The literal full arithmetic series of actual all-cusp continuous densities. -/
def short (T Δ : ℝ) (t : ℝ) : ℂ := ∑'p,shortTerm χ T Δ p t

variable (hχ : χ^2≠1)

include hχ in
lemma low_term_integrable (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (lowTerm χ T p) :=
  (low_even_integrable χ hχ T hT p).const_mul _

include hχ in
lemma low_term_bound (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    (∫t : ℝ,‖lowTerm χ T p t‖)≤
      ‖InfiniteWeightedAFEConvergence.coefficient p‖*‖OriginalWeightedAFETrace.rightVector T hT χ p‖*‖OriginalWeightedAFETrace.leftVector T hT χ p‖ := by
  simp only [lowTerm,norm_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (low_even_bound χ hχ T hT p) (norm_nonneg _)).trans_eq (by ring)

include hχ in
/-- Summability of actual L1 masses is discharged by the original weighted vector theorem. -/
lemma low_summable_mass (T : ℝ) (hT : 0<T) :
    Summable (fun p : EisensteinAFE.CubicIndex q=>∫t : ℝ,‖lowTerm χ T p t‖) :=
  (InfiniteWeightedAFEConvergence.norm_criterion T hT χ).of_nonneg_of_le
    (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (low_term_bound χ hχ T hT)

include hχ in
lemma low_ae_summable_norm (T : ℝ) (hT : 0<T) :
    ∀ᵐt : ℝ,Summable (fun p=>‖lowTerm χ T p t‖) :=
  L1SeriesInterchange.ae_summable_norm _ (low_term_integrable χ hχ T hT) (low_summable_mass χ hχ T hT)

include hχ in
lemma low_integrable_norm_sum (T : ℝ) (hT : 0<T) :
    Integrable (fun t : ℝ=>∑'p,‖lowTerm χ T p t‖) :=
  L1SeriesInterchange.integrable_norm_sum _ (low_term_integrable χ hχ T hT) (low_summable_mass χ hχ T hT)

include hχ in
lemma low_integrable (T : ℝ) (hT : 0<T) : Integrable (low χ T) :=
  L1SeriesInterchange.integrable_sum _ (low_term_integrable χ hχ T hT) (low_summable_mass χ hχ T hT)

include hχ in
lemma low_summable_integrals (T : ℝ) (hT : 0<T) :
    Summable (fun p : EisensteinAFE.CubicIndex q=>‖∫t : ℝ,lowTerm χ T p t‖) :=
  (low_summable_mass χ hχ T hT).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun _=>norm_integral_le_integral_norm _)

include hχ in
/-- Genuine Bochner Fubini, with every original cubic index and no scalar-decomposition premise. -/
lemma low_hasSum_integral (T : ℝ) (hT : 0<T) :
    HasSum (fun p : EisensteinAFE.CubicIndex q=>∫t : ℝ,lowTerm χ T p t) (∫t : ℝ,low χ T t) :=
  L1SeriesInterchange.hasSum_integral _ (low_term_integrable χ hχ T hT) (low_summable_mass χ hχ T hT)

include hχ in
lemma low_exchange (T : ℝ) (hT : 0<T) :
    (∑'p : EisensteinAFE.CubicIndex q,∫t : ℝ,lowTerm χ T p t)=∫t : ℝ,low χ T t :=
  (low_hasSum_integral χ hχ T hT).tsum_eq

include hχ in
lemma short_term_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (shortTerm χ T Δ p) :=
  (short_even_integrable χ hχ T Δ hΔ hT p).const_mul _

include hχ in
lemma short_term_bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    (∫t : ℝ,‖shortTerm χ T Δ p t‖)≤
      ‖InfiniteWeightedShortAFEConvergence.coefficient p‖*‖OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p‖*‖OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p‖ := by
  simp only [shortTerm,norm_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (short_even_bound χ hχ T Δ hΔ hT p) (norm_nonneg _)).trans_eq (by ring)

include hχ in
/-- Summability of actual L1 masses is discharged by the original weighted vector theorem. -/
lemma short_summable_mass (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Summable (fun p : EisensteinAFE.CubicIndex q=>∫t : ℝ,‖shortTerm χ T Δ p t‖) :=
  (InfiniteWeightedShortAFEConvergence.norm_criterion T Δ hΔ hT χ).of_nonneg_of_le
    (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (short_term_bound χ hχ T Δ hΔ hT)

include hχ in
lemma short_ae_summable_norm (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∀ᵐt : ℝ,Summable (fun p=>‖shortTerm χ T Δ p t‖) :=
  L1SeriesInterchange.ae_summable_norm _ (short_term_integrable χ hχ T Δ hΔ hT) (short_summable_mass χ hχ T Δ hΔ hT)

include hχ in
lemma short_integrable_norm_sum (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (fun t : ℝ=>∑'p,‖shortTerm χ T Δ p t‖) :=
  L1SeriesInterchange.integrable_norm_sum _ (short_term_integrable χ hχ T Δ hΔ hT) (short_summable_mass χ hχ T Δ hΔ hT)

include hχ in
lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : Integrable (short χ T Δ) :=
  L1SeriesInterchange.integrable_sum _ (short_term_integrable χ hχ T Δ hΔ hT) (short_summable_mass χ hχ T Δ hΔ hT)

include hχ in
lemma short_summable_integrals (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Summable (fun p : EisensteinAFE.CubicIndex q=>‖∫t : ℝ,shortTerm χ T Δ p t‖) :=
  (short_summable_mass χ hχ T Δ hΔ hT).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun _=>norm_integral_le_integral_norm _)

include hχ in
/-- Genuine Bochner Fubini, with every original cubic index and no scalar-decomposition premise. -/
lemma short_hasSum_integral (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    HasSum (fun p : EisensteinAFE.CubicIndex q=>∫t : ℝ,shortTerm χ T Δ p t) (∫t : ℝ,short χ T Δ t) :=
  L1SeriesInterchange.hasSum_integral _ (short_term_integrable χ hχ T Δ hΔ hT) (short_summable_mass χ hχ T Δ hΔ hT)

include hχ in
lemma short_exchange (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (∑'p : EisensteinAFE.CubicIndex q,∫t : ℝ,shortTerm χ T Δ p t)=∫t : ℝ,short χ T Δ t :=
  (short_hasSum_integral χ hχ T Δ hΔ hT).tsum_eq

end DirichletWeylBound.AllCuspInfiniteAFEDensity
