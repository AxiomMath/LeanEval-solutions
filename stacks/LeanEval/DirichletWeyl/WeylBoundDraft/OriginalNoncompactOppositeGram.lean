module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenPoincareGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactFiniteVector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNoncompactOppositeGram
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2 OriginalNoncompactPoincare OriginalReflectionParity
open scoped Topology ComplexConjugate

/-- The genuine negative-frequency noncompact class is the bounded reflection of the proved positive limit. -/
def negativeVector {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0 < n)
    (φ : ℝ → ℂ) (hφ : ContinuousOn φ (Ioi 0)) : DomainL2 q :=
  OriginalReflection.operator χ (vector χ n hn φ hφ)

/-- The signed original Gram at two independently varying genuine compact cutoffs. -/
def compactGram {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℕ) (φ : ℝ → ℂ) (p : ℕ × ℕ) : ℂ :=
  PoincareGram.gram χ (n:ℤ) (-(m:ℤ))
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation p.1 φ))
    (PoincareBesselScaling.seed m (PositiveSeedApproximation.approximation p.2 φ))

/-- The literal limit of original signed compact Gram integrals; its existence is proved below. -/
def gramLimit {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℕ) (φ : ℝ → ℂ) : ℂ :=
  limUnder atTop (compactGram χ n m φ)

lemma compactGram_inner {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (Ioi 0)) (p : ℕ × ℕ) :
    compactGram χ n m φ p = inner ℂ (compactVector χ m hm φ hφ p.2)
      (OriginalReflection.operator χ (compactVector χ n hn φ hφ p.1)) := by
  unfold compactGram compactVector
  rw [OriginalEvenPoincareGram.cross_inner]

variable (F : ℝ → ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0 ≤ CF)
  (hFb : ∀ r, ‖F r‖ ≤ CF * Real.exp r)
  (he : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

include hFm hCF hFb he in
/-- Actual negative-frequency compact Poincare vectors converge strongly by bounded reflection. -/
theorem tendsto_negative (n : ℕ) (hn : 0 < n) :
    Tendsto (fun k => OriginalReflection.operator χ
      (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k)) atTop
      (𝓝 (negativeVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))) :=
  tendsto_map F hF hFm hCF hFb he χ (OriginalReflection.operator χ) n hn

include hFm hCF hFb he in
/-- The raw signed original Gram converges with two independent cutoffs to the genuine cross inner product. -/
theorem tendsto_gram (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Tendsto (compactGram χ n m (LogSchwartzSeed.seed F)) atTop
      (𝓝 (inner ℂ (vector χ m hm (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))
        (negativeVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))) := by
  have h := ((tendsto_vector F hF hFm hCF hFb he χ m hm).comp
    MixedKernelCutoffLimit.tendsto_snd_atTop).inner (𝕜 := ℂ)
    ((tendsto_negative F hF hFm hCF hFb he χ n hn).comp MixedKernelCutoffLimit.tendsto_fst_atTop)
  simpa only [Function.comp_def, ← compactGram_inner χ n m hn hm] using h

include hFm hCF hFb he in
lemma inner_eq (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (vector χ m hm (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))
      (negativeVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =
        gramLimit χ n m (LogSchwartzSeed.seed F) :=
  (tendsto_gram F hF hFm hCF hFb he χ n m hn hm).limUnder_eq.symm

/-- Exact finite opposite geometry, with the original amplitudes and character twists left explicit. -/
def geometry {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ) (φ : ℝ → ℂ) : ℝ :=
  (∑ j ∈ s, ∑ i ∈ s, conj (a j)*a i*gramLimit χ (n i) (n j) φ).re

variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ) (hn : ∀ i, 0 < n i)

include hFm hCF hFb he in
lemma cross_value :
    (inner ℂ (OriginalNoncompactFiniteVector.value χ s a n hn (LogSchwartzSeed.seed F)
      (LogSchwartzSeed.continuousOn hF))
      (OriginalReflection.operator χ (OriginalNoncompactFiniteVector.value χ s a n hn
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))).re =
      geometry χ s a n (LogSchwartzSeed.seed F) := by
  apply congrArg Complex.re
  unfold OriginalNoncompactFiniteVector.value
  rw [map_sum, sum_inner]
  simp only [map_smul, inner_smul_left, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  change a i * (conj (a j) * inner ℂ _ (negativeVector χ (n i) (hn i) _ _)) = _
  rw [inner_eq F hF hFm hCF hFb he χ]
  ring

include hFm hCF hFb he in
/-- The true even noncompact vector has half the sum of its same-sign and opposite-sign geometric limits. -/
theorem norm_even_value :
    ‖evenPart χ (OriginalNoncompactFiniteVector.value χ s a n hn (LogSchwartzSeed.seed F)
      (LogSchwartzSeed.continuousOn hF))‖^2 =
      (OriginalNoncompactFiniteVector.geometry χ s a n (LogSchwartzSeed.seed F) +
        geometry χ s a n (LogSchwartzSeed.seed F))/2 := by
  rw [OriginalEvenHilbert.norm_even_sq,
    OriginalNoncompactFiniteVector.norm_sq_eq F hF hFm hCF hFb he χ,
    cross_value F hF hFm hCF hFb he χ]

end DirichletWeylBound.OriginalNoncompactOppositeGram
