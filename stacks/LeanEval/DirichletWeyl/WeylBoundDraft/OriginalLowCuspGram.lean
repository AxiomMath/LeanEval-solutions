module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowCuspCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowCuspGram
open Complex MeasureTheory Set CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open OriginalKLLowTest
open scoped ComplexConjugate

variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
    {ι : Type*} (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (lam : ι→ℝ) (hLam : ∀j,0≤lam j)
    (hd : ∀j,(e j).val∈Domain (character χ) (norm_character χ))
    (he : ∀j,laplacian (character χ) (norm_character χ) ⟨(e j).val,hd j⟩=(lam j:ℂ) • (e j).val)
    (μ : ℕ→ι→ℝ)
    (hL : ∀j,OriginalHeckeNormalization.Laws χ ⟨(e j).val,hd j⟩ (lam j) (he j) (fun p => μ p j))

include hT hn hLam hL in
/-- Actual canonical normalized Hecke coefficients of the noncompact low-test vector. -/
theorem coefficient_eq (j : ι) :
    OriginalPoincareParseval.coefficient χ e (OriginalLowTestHilbert.vector T hT χ s a n hn) j=
      conj (OriginalHeckeCoefficients.coefficient χ ⟨(e j).val,hd j⟩ (lam j) (he j) 1)*
        OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam j:ℂ))) 1 (seed T)*
        OriginalCuspCommonCoefficient.polynomial χ ⟨(e j).val,hd j⟩ (lam j) (he j) s a n :=
  OriginalLowCuspCoefficient.inner_twisted_vector T hT χ ⟨(e j).val,hd j⟩ (lam j) (hLam j)
    (he j) (fun p => μ p j) (hL j) s a n hn

include hT hn hLam hL in
/-- The existing literal cuspTerm now equals the genuine noncompact coefficient norm. -/
theorem coefficient_norm_sq (j : ι) :
    ‖OriginalPoincareParseval.coefficient χ e (OriginalLowTestHilbert.vector T hT χ s a n hn) j‖^2=
      OriginalCuspCommonGram.cuspTerm χ s a n (seed T) e lam hd he j := by
  rw [coefficient_eq T hT χ s a n hn e lam hLam hd he μ hL j]
  exact CommonCoefficientAlgebra.norm_sq_factor _ _ _

include hT hn hLam hL in
/-- Absolute summability of the true complete ordinary-and-exceptional low-test cusp series. -/
theorem summable_cusp : Summable (OriginalCuspCommonGram.cuspTerm χ s a n (seed T) e lam hd he) := by
  have h := OriginalPoincareParseval.absolute_series χ e
    (OriginalLowTestHilbert.vector T hT χ s a n hn) (OriginalLowTestHilbert.vector T hT χ s a n hn)
  simpa only [norm_mul,norm_conj,←pow_two,coefficient_norm_sq T hT χ s a n hn e lam hLam hd he μ hL] using h

variable (hχ : χ^2≠1) (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N)

include hT hn hLam hL hχ hN hnN in
/-- Exact actual low-test normalized cusp Gram, with the genuine remaining spectral norm retained. -/
theorem gram_identity :
    OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (seed T)=
      (∑'j,OriginalCuspCommonGram.cuspTerm χ s a n (seed T) e lam hd he j)+
      (2*Real.pi)⁻¹*(∫t:ℝ,OriginalLowTestGeometry.density T χ s a n t)+
      ‖OriginalFrickeChannelParseval.residual χ hχ (OriginalLowTestHilbert.vector T hT χ s a n hn)‖^2 := by
  simpa only [coefficient_norm_sq T hT χ s a n hn e lam hLam hd he μ hL] using
    OriginalLowTestHilbert.norm_sq_identity T hT χ hχ s a n hn N hN hnN e

include hT hn hLam hL hχ hN hnN in
/-- The true canonical cusp and selected continuous low-test terms obey the full Gram bound. -/
theorem joint_bessel :
    (∑'j,OriginalCuspCommonGram.cuspTerm χ s a n (seed T) e lam hd he j)+
      (2*Real.pi)⁻¹*(∫t:ℝ,OriginalLowTestGeometry.density T χ s a n t)≤
    OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (seed T) := by
  rw [gram_identity T hT χ s a n hn e lam hLam hd he μ hL hχ N hN hnN]
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.OriginalLowCuspGram
