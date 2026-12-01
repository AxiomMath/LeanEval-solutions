module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowTestHilbert
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTestExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSeedExponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLowTestExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassSpectralOrderBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowCuspCoefficient
open Real Complex MeasureTheory Set OriginalKLLowTest EffectiveNebentypus AutomorphicLaplacian
open scoped ComplexConjugate

/-- Every canonical nonnegative spectral order has an absolutely convergent actual low-test transform. -/
theorem integrable_canonical (T : ℝ) (hT : 0<T) {lam : ℝ} (hlam : 0≤lam) :
    IntegrableOn (fun y => seed T y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) 1 y)) (Ioi 0) := by
  let ν : ℂ := Complex.sqrt (1/4-(lam:ℂ))
  have hz : |(-I*ν).im|<1 := by
    simpa only [mul_im,neg_re,neg_im,I_re,I_im,neg_zero,zero_mul,neg_mul,one_mul,zero_add,abs_neg]
      using (MaassSpectralOrderBound.sqrt_bound hlam).trans_lt (by norm_num : (1/2:ℝ)<1)
  have H := OriginalKLExceptional.integrable_transform (KLLowTestExceptional.continuous T hT)
    (OriginalKLLowTestExceptional.spatial_moment T hT) (z:=-I*ν) hz
  have he : I*(-I*ν)=ν := by simp [←mul_assoc]
  simpa only [he,OriginalKLLowTest.seed,OriginalKLSynthesisSeed.seed,KLLowTestExceptional.synthesis] using H

variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ) (hlam : 0≤lam)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (μ : ℕ→ℝ) (hL : OriginalHeckeNormalization.Laws χ u lam he μ)

include hlam hL in
/-- The true noncompact low-test vector has its literal first Fourier coefficient and normalized
Hecke polynomial, including the zero-first-coefficient branch. -/
theorem inner_twisted_vector {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i) :
    inner ℂ u.val (OriginalLowTestHilbert.vector T hT χ s a n hn)=
      conj (OriginalHeckeCoefficients.coefficient χ u lam he 1)*
        OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (seed T)*
        OriginalCuspCommonCoefficient.polynomial χ u lam he s a n := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have heT := (isometry T hT).1
  rw [seed_eq T hT] at heT
  have hi := integrable_canonical T hT hlam
  rw [seed_eq T hT] at hi
  have hh (i:κ) := OriginalNoncompactSpectral.inner_eq_transform (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb heT χ (n i) (hn i) u.val
    (Complex.sqrt (1/4-(lam:ℂ))) (OriginalHeckeCoefficients.coefficient χ u lam he (n i:ℤ))
    (OriginalHeckeCoefficients.coefficient_spec χ u lam he (n i:ℤ) (by exact_mod_cast (hn i).ne')) hi
  simp only [←seed_eq T hT] at hh
  simp only [OriginalLowTestHilbert.vector,OriginalNoncompactFiniteVector.value,inner_sum,inner_smul_right,hh]
  exact CommonCoefficientAlgebra.finite_factor s a _ _ _ _ _
    (fun i _ => OriginalCuspCommonCoefficient.twisted_eq χ u lam he μ hL (n i) (hn i))

end DirichletWeylBound.OriginalLowCuspCoefficient
