module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareEisensteinTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEisensteinGram
open Complex MeasureTheory Set CompactQuotientL2 PoincareDomainL2 HyperbolicQuotient
open OriginalChannelStandardDensity EisensteinContinuation EisensteinCriticalDomain
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- The literal genuine continued Eisenstein pairing in the original quotient domain. -/
def coefficient (F : DomainL2 q) (t : ℝ) : ℂ :=
  ∫ z in gamma0Domain q, conj (continuedE χ (criticalPoint t) (z.re,z.im))*F z

lemma parameter_rescale (t : ℝ) :
    (1/2+2*Real.pi*I*((t/(2*Real.pi):ℝ):ℂ))=criticalPoint t := by
  unfold criticalPoint
  push_cast
  field_simp

/-- Actual standard channel coefficient equals the literal original Eisenstein pairing a.e. -/
theorem standardTransform_ae (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    standardTransform χ hχ (value χ n φ hφ ha hs) =ᵐ[volume]
      coefficient χ (value χ n φ hφ ha hs) := by
  filter_upwards [rescale_ae (OriginalPoincareEisensteinTransform.channelTransform_ae χ hχ n φ hφ ha hs)] with t ht
  simpa only [standardTransform,coefficient,parameter_rescale] using ht

include hχ in
lemma integrable_pair (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (t : ℝ) :
    IntegrableOn (fun z : UpperHalfPlane => conj (continuedE χ (criticalPoint t) (z.re,z.im))*
      value χ n φ hφ ha hs z) (gamma0Domain q) :=
  OriginalPoincareEisensteinTransform.integrable_critical_pair χ hχ n φ hφ ha hs t

include hχ in
/-- Absolute spectral convergence follows from the genuine Hilbert channel, not an extra hypothesis. -/
theorem integrable_coefficient_product
    (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hs : Function.support φ⊆Icc a b) (ht : Function.support ψ⊆Icc c d) :
    Integrable (fun t => inner ℂ (coefficient χ (value χ m ψ hψ hc ht) t)
      (coefficient χ (value χ n φ hφ ha hs) t)) volume := by
  apply (OriginalChannelStandardDensity.integrable_inner χ hχ
    (value χ m ψ hψ hc ht) (value χ n φ hφ ha hs)).congr
  filter_upwards [standardTransform_ae χ hχ n φ hφ ha hs,
    standardTransform_ae χ hχ m ψ hψ hc ht] with t hf hg
  rw [hf,hg]

include hχ in
/-- Actual squared Eisenstein coefficient density is integrable on the full real spectral line. -/
lemma integrable_norm_sq (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    Integrable (fun t => ‖coefficient χ (value χ n φ hφ ha hs) t‖^2) volume := by
  have hi := integrable_coefficient_product χ hχ n n φ φ hφ hφ ha ha hs hs
  apply (Complex.reCLM.integrable_comp hi).congr
  apply ae_of_all
  intro t
  change (inner ℂ (coefficient χ (value χ n φ hφ ha hs) t)
    (coefficient χ (value χ n φ hφ ha hs) t)).re = _
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (coefficient χ (value χ n φ hφ ha hs) t)).symm

/-- Exact original cusp/Eisenstein/residual Gram identity. The remaining original components are retained. -/
theorem gram_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hs : Function.support φ⊆Icc a b) (ht : Function.support ψ⊆Icc c d) :
    PoincareGram.gram χ n m φ ψ =
      (∑' i, OriginalPoincareParseval.coefficient χ e (value χ n φ hφ ha hs) i*
        conj (OriginalPoincareParseval.coefficient χ e (value χ m ψ hψ hc ht) i))+
      (2*Real.pi)⁻¹ • (∫ t : ℝ, inner ℂ (coefficient χ (value χ m ψ hψ hc ht) t)
        (coefficient χ (value χ n φ hφ ha hs) t))+
      inner ℂ (OriginalChannelParseval.residual χ hχ (value χ m ψ hψ hc ht))
        (OriginalChannelParseval.residual χ hχ (value χ n φ hφ ha hs)) := by
  have hh : (∫ t : ℝ, inner ℂ (standardTransform χ hχ (value χ m ψ hψ hc ht) t)
      (standardTransform χ hχ (value χ n φ hφ ha hs) t)) =
        ∫ t : ℝ, inner ℂ (coefficient χ (value χ m ψ hψ hc ht) t)
          (coefficient χ (value χ n φ hφ ha hs) t) := by
    apply integral_congr_ae
    filter_upwards [standardTransform_ae χ hχ n φ hφ ha hs,
      standardTransform_ae χ hχ m ψ hψ hc ht] with t hf hg
    rw [hf,hg]
  rw [gram_eq_inner χ n m φ ψ hφ hψ ha hc hs ht,
    OriginalChannelParseval.inner_identity χ hχ e,hh]

include hχ in
/-- A genuine original geometric bound for the cusp and actual continued-Eisenstein diagonal density. -/
theorem bessel {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) :
    (∑' i, ‖OriginalPoincareParseval.coefficient χ e (value χ n φ hφ ha hs) i‖^2)+
      (2*Real.pi)⁻¹*(∫ t : ℝ, ‖coefficient χ (value χ n φ hφ ha hs) t‖^2) ≤
      (PoincareGram.gram χ n n φ φ).re := by
  have h := OriginalChannelParseval.poincare_bessel χ hχ e n φ hφ ha hs
  have hh : (∫ t : ℝ, ‖standardTransform χ hχ (value χ n φ hφ ha hs) t‖^2)=
      ∫ t : ℝ, ‖coefficient χ (value χ n φ hφ ha hs) t‖^2 := by
    apply integral_congr_ae
    filter_upwards [standardTransform_ae χ hχ n φ hφ ha hs] with t ht
    rw [ht]
  rwa [hh] at h

end DirichletWeylBound.OriginalEisensteinGram
