module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannelParseval
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeCommonBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeNormalizedEigenbasis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspCommonGram
open Complex MeasureTheory Set CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open OriginalPoincareBessel PoincareBesselScaling
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
  (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N)
  (φ : ℝ → ℂ) (hφ : Continuous φ) {l b : ℝ} (hl : 0<l) (hb : 0≤b)
  (hs : Function.support φ⊆Icc l b)

/-- The literal root common-seed vector with its exact character twist. -/
def vector : DomainL2 q := OriginalFrickeFiniteBessel.twistedVector χ s a n
  (fun i => seed (n i) φ) (fun i => PoincareBesselScaling.continuous (n i) φ hφ)
  (show 0<l/(N:ℝ) from div_pos hl (by exact_mod_cast hN))
  (fun i => support_uniform (n i) N (hn i) (hnN i) φ hl hb hs)

/-- The literal full finite diagonal-plus-Kloosterman matrix, with no estimated off-diagonal. -/
def geometry : ℂ := OriginalEisensteinFiniteGeometry.geometricMatrix χ s
  (fun i => a i*conj (χ (n i:ZMod q))) (fun i => (n i:ℤ)) (fun i => seed (n i) φ)
  (show 0<l/(N:ℝ) from div_pos hl (by exact_mod_cast hN))

lemma norm_sq_geometry : ‖vector χ s a n N hN hn hnN φ hφ hl hb hs‖^2=
    (geometry χ s a n N hN φ hl).re :=
  OriginalEisensteinFiniteGeometry.norm_sq_eq χ s _ _ _ _ _ _

variable {ι : Type*} (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
  (lam : ι → ℝ)
  (hd : ∀j,(e j).val∈Domain (character χ) (norm_character χ))
  (he : ∀j,laplacian (character χ) (norm_character χ) ⟨(e j).val,hd j⟩=(lam j:ℂ) • (e j).val)
  (μ : ℕ → ι → ℝ)
  (hL : ∀j,OriginalHeckeNormalization.Laws χ ⟨(e j).val,hd j⟩ (lam j) (he j) (fun p => μ p j))

/-- The actual nonnegative cusp spectral term, retaining canonical ordinary and exceptional orders. -/
def cuspTerm (j : ι) : ℝ :=
  ‖OriginalHeckeCoefficients.coefficient χ ⟨(e j).val,hd j⟩ (lam j) (he j) 1‖^2*
    ‖transform (Complex.sqrt (1/4-(lam j:ℂ))) 1 φ‖^2*
    ‖OriginalCuspCommonCoefficient.polynomial χ ⟨(e j).val,hd j⟩ (lam j) (he j) s a n‖^2

include hL in
lemma coefficient_eq (j : ι) :
    OriginalPoincareParseval.coefficient χ e (vector χ s a n N hN hn hnN φ hφ hl hb hs) j=
      conj (OriginalHeckeCoefficients.coefficient χ ⟨(e j).val,hd j⟩ (lam j) (he j) 1)*
        transform (Complex.sqrt (1/4-(lam j:ℂ))) 1 φ*
        OriginalCuspCommonCoefficient.polynomial χ ⟨(e j).val,hd j⟩ (lam j) (he j) s a n :=
  OriginalCuspCommonCoefficient.inner_twisted_vector χ ⟨(e j).val,hd j⟩ (lam j) (he j)
    (fun p => μ p j) (hL j) s a n (fun i _ => hn i) φ _ _ _

include hL in
lemma coefficient_norm_sq (j : ι) :
    ‖OriginalPoincareParseval.coefficient χ e (vector χ s a n N hN hn hnN φ hφ hl hb hs) j‖^2=
      cuspTerm χ s a n φ e lam hd he j := by
  rw [coefficient_eq χ s a n N hN hn hnN φ hφ hl hb hs e lam hd he μ hL j]
  exact CommonCoefficientAlgebra.norm_sq_factor _ _ _

include hL hN hn hnN hφ hl hb hs in
lemma summable_cusp : Summable (cuspTerm χ s a n φ e lam hd he) := by
  have h := OriginalPoincareParseval.absolute_series χ e
    (vector χ s a n N hN hn hnN φ hφ hl hb hs)
    (vector χ s a n N hN hn hnN φ hφ hl hb hs)
  simpa only [norm_mul,norm_conj,←pow_two,coefficient_norm_sq χ s a n N hN hn hnN φ hφ hl hb hs e lam hd he μ hL] using h

lemma cuspTerm_nonneg (j : ι) : 0≤cuspTerm χ s a n φ e lam hd he j := by
  unfold cuspTerm
  positivity

lemma cuspTerm_zero (j : ι)
    (h₁ : OriginalHeckeCoefficients.coefficient χ ⟨(e j).val,hd j⟩ (lam j) (he j) 1=0) :
    cuspTerm χ s a n φ e lam hd he j=0 := by
  simp only [cuspTerm,h₁,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul]

variable (hχ : χ^2≠1)

lemma fricke_norm_sq :
    ‖OriginalFrickeChannel.projection χ hχ (vector χ s a n N hN hn hnN φ hφ hl hb hs)‖^2=
      (2*Real.pi)⁻¹*(∫t : ℝ,ActualFrickeDensity.actualDensity χ t*
        OriginalFrickeCommonBessel.weight φ t*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2) := by
  have h := OriginalFrickeFiniteBessel.projected_norm_sq χ hχ s a n
    (fun i => seed (n i) φ) (fun i => PoincareBesselScaling.continuous (n i) φ hφ)
    (show 0<l/(N:ℝ) from div_pos hl (by exact_mod_cast hN))
    (fun i => support_uniform (n i) N (hn i) (hnN i) φ hl hb hs) (fun i _ => hn i)
  simpa only [vector,OriginalFrickeCommonBessel.density_eq χ s a n φ (fun i _ => hn i)] using h

include hL in
/-- Exact full cusp plus actual selected Fricke density plus true residual norm squared. -/
theorem gram_identity :
    (geometry χ s a n N hN φ hl).re=
      (∑'j,cuspTerm χ s a n φ e lam hd he j)+
      (2*Real.pi)⁻¹*(∫t : ℝ,ActualFrickeDensity.actualDensity χ t*
        OriginalFrickeCommonBessel.weight φ t*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2)+
      ‖OriginalFrickeChannelParseval.residual χ hχ (vector χ s a n N hN hn hnN φ hφ hl hb hs)‖^2 := by
  have h := OriginalFrickeChannelParseval.norm_sq_identity χ hχ e
    (vector χ s a n N hN hn hnN φ hφ hl hb hs)
  rw [← OriginalFrickeChannel.integral_norm_sq] at h
  rw [norm_sq_geometry,fricke_norm_sq χ s a n N hN hn hnN φ hφ hl hb hs hχ] at h
  simpa only [coefficient_norm_sq χ s a n N hN hn hnN φ hφ hl hb hs e lam hd he μ hL] using h

include hL hn hnN hφ hb hs hχ in
/-- Nonnegative residual gives a genuine joint cusp and selected continuous Bessel inequality. -/
theorem spectral_bound :
    (∑'j,cuspTerm χ s a n φ e lam hd he j)+
      (2*Real.pi)⁻¹*(∫t : ℝ,ActualFrickeDensity.actualDensity χ t*
        OriginalFrickeCommonBessel.weight φ t*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2)≤
      (geometry χ s a n N hN φ hl).re := by
  rw [gram_identity χ s a n N hN hn hnN φ hφ hl hb hs e lam hd he μ hL hχ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A genuine original simultaneous Hilbert basis supplies the exact summable common-polynomial
Gram. No first-coefficient nonvanishing, parity restriction or ordinary-spectrum cutoff is assumed. -/
theorem exists_basis_gram :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (lam : ι → ℝ)
      (hd : ∀j,(e j).val∈Domain (character χ) (norm_character χ))
      (he : ∀j,laplacian (character χ) (norm_character χ) ⟨(e j).val,hd j⟩=(lam j:ℂ) • (e j).val)
      (μ : ℕ → ι → ℝ),
      (∀j,0≤lam j) ∧
      (∀j,OriginalHeckeNormalization.Laws χ ⟨(e j).val,hd j⟩ (lam j) (he j) (fun p => μ p j)) ∧
      (∀p : ℕ,∀hp : p.Prime,∀hpq : p.Coprime q,
        let : Fact p.Prime := ⟨hp⟩
        ∀j,χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e j).val=(μ p j:ℂ) • (e j).val) ∧
      Summable (cuspTerm χ s a n φ e lam hd he) ∧
      Integrable (fun t : ℝ => ActualFrickeDensity.actualDensity χ t*
        OriginalFrickeCommonBessel.weight φ t*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2) ∧
      (geometry χ s a n N hN φ hl).re=
        (∑'j,cuspTerm χ s a n φ e lam hd he j)+
        (2*Real.pi)⁻¹*(∫t : ℝ,ActualFrickeDensity.actualDensity χ t*
          OriginalFrickeCommonBessel.weight φ t*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2)+
        ‖OriginalFrickeChannelParseval.residual χ hχ (vector χ s a n N hN hn hnN φ hφ hl hb hs)‖^2 := by
  classical
  obtain ⟨ι,e,lam,μ,hL,hT,_⟩ := OriginalHeckeNormalizedEigenbasis.exists_basis χ
  choose hd he hnorm using (fun j => (hL j).2)
  exact ⟨ι,e,lam,hd,he,μ,fun j => (hL j).1,hnorm,hT,
    summable_cusp χ s a n N hN hn hnN φ hφ hl hb hs e lam hd he μ hnorm,
    OriginalFrickeCommonBessel.integrable_density χ s a n N hN hn hnN φ hφ hl hb hs hχ,
    gram_identity χ s a n N hN hn hnN φ hφ hl hb hs e lam hd he μ hnorm hχ⟩

end DirichletWeylBound.OriginalCuspCommonGram
