module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMixedGramLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNoncompactPoincare
open Real MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2
open scoped Topology ComplexConjugate

/-- A logarithmic Schwartz seed has finite original vertical energy by exponential substitution. -/
lemma integrable_energy (F : SchwartzMap ℝ ℂ) :
    IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0) := by
  apply (integrable_comp_exp (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2)).mp
  have hi := (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2)
  refine hi.congr (Filter.Eventually.of_forall fun r => ?_)
  symm
  simp only [smul_eq_mul,LogSchwartzSeed.seed,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (exp_pos r).le,log_exp]
  field_simp

/-- Two-parameter mixed-inner-product convergence implies Cauchy convergence in the actual space. -/
lemma cauchySeq_of_mixed_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : ℕ→E) (L : ℂ)
    (h : Tendsto (fun p:ℕ×ℕ => inner ℂ (u p.2) (u p.1)) atTop (𝓝 L)) : CauchySeq u := by
  have hd : Tendsto (fun k:ℕ => ‖u k‖^2) atTop (𝓝 L.re) := by
    have hh := (Complex.continuous_re.tendsto L).comp (h.comp tendsto_atTop_diagonal)
    change Tendsto (fun k:ℕ => RCLike.re (inner ℂ (u k) (u k))) atTop (𝓝 L.re) at hh
    simpa only [← norm_sq_eq_re_inner] using hh
  have hz := ((hd.comp MixedKernelCutoffLimit.tendsto_snd_atTop).sub
    (((Complex.continuous_re.tendsto L).comp h).const_mul 2)).add
      (hd.comp MixedKernelCutoffLimit.tendsto_fst_atTop)
  have hs : Tendsto (fun p:ℕ×ℕ => ‖u p.2-u p.1‖^2) atTop (𝓝 (0:ℝ)) := by
    have hl : L.re-2*L.re+L.re=0 := by ring
    rw [hl] at hz
    convert hz using 1
    ext p
    exact norm_sub_sq (𝕜:=ℂ) _ _
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm,norm_sub_rev] using ht

/-- An actual compact Poincare vector in the original fundamental-domain Hilbert space. -/
def compactVector {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0<n)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) : DomainL2 q :=
  PoincareDomainL2.value χ (n:ℤ)
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ))

/-- The canonical noncompact vector is the Hilbert limit of the original compact Poincare vectors. -/
def vector {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0<n)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) : DomainL2 q :=
  limUnder atTop (compactVector χ n hn φ hφ)

variable (F : ℝ→ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
  (hFb : ∀s,‖F s‖≤CF*exp s)
  (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

include hFm hCF hFb he

/-- Mixed inner products of the actual original vectors have the literal full geometric limit. -/
theorem tendsto_inner (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    Tendsto (fun p:ℕ×ℕ => inner ℂ
      (compactVector χ m hm (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) p.2)
      (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) p.1)) atTop
      (𝓝 (OriginalMixedGramLimit.gramLimit χ n m (LogSchwartzSeed.seed F))) := by
  have h := OriginalMixedGramLimit.tendsto_gram F hF hFm hCF hFb he n m hn hm χ
  simpa only [compactVector,← PoincareDomainL2.gram_eq_inner] using h

/-- Genuine quotient-Hilbert Cauchy convergence, proved from mixed cutoffs. -/
theorem cauchy (n : ℕ) (hn : 0<n) :
    CauchySeq (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) :=
  cauchySeq_of_mixed_inner _ _ (tendsto_inner F hF hFm hCF hFb he χ n n hn hn)

/-- The actual compact vectors converge strongly to the canonical original Poincare limit. -/
theorem tendsto_vector (n : ℕ) (hn : 0<n) :
    Tendsto (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) atTop
      (𝓝 (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy F hF hFm hCF hFb he χ n hn))

/-- Exact inner product of the genuine Hilbert limits, retaining the complete modulus series. -/
theorem inner_eq (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    inner ℂ (vector χ m hm (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))
      (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =
      OriginalMixedGramLimit.gramLimit χ n m (LogSchwartzSeed.seed F) := by
  have ht := ((tendsto_vector F hF hFm hCF hFb he χ m hm).comp
    MixedKernelCutoffLimit.tendsto_snd_atTop).inner (𝕜:=ℂ)
      ((tendsto_vector F hF hFm hCF hFb he χ n hn).comp MixedKernelCutoffLimit.tendsto_fst_atTop)
  exact tendsto_nhds_unique ht (tendsto_inner F hF hFm hCF hFb he χ n m hn hm)

/-- Exact positive norm of each true noncompact Poincare vector. -/
theorem norm_sq_eq (n : ℕ) (hn : 0<n) :
    ‖vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)‖^2 =
      (OriginalMixedGramLimit.gramLimit χ n n (LogSchwartzSeed.seed F)).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),inner_eq F hF hFm hCF hFb he χ]
  rfl

/-- Strong convergence is preserved by every continuous linear map on the original Hilbert space. -/
theorem tendsto_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : DomainL2 q →L[ℂ] E) (n : ℕ) (hn : 0<n) :
    Tendsto (fun k => T (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k)) atTop
      (𝓝 (T (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))) :=
  T.continuous.continuousAt.tendsto.comp (tendsto_vector F hF hFm hCF hFb he χ n hn)

end DirichletWeylBound.OriginalNoncompactPoincare
