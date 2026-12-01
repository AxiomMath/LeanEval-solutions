module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowBilinearGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowCuspGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowSpectralWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.BilinearCoefficientAlgebra

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowBilinearSpectrum
open Real Complex MeasureTheory Set OriginalKLLowTest OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate

variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Exact actual selected coefficient of a finite low-test family. -/
lemma standard_ae (hχ : χ^2≠1) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i,0<n i) (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N) :
    OriginalFrickeChannel.standardTransform χ hχ (OriginalLowTestHilbert.vector T hT χ s a n hn) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (OriginalFrickeCommonBessel.heckePolynomial χ s a n t*
          OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (seed T)) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have hi (t:ℝ) := OriginalKLLowGeometry.integrable_transform T hT t
  simp only [seed_eq T hT] at hi
  have H := OriginalNoncompactSpectral.standard_finite (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb he χ hχ s a n hn N hN hnN hi
  simpa only [←seed_eq T hT,OriginalLowTestHilbert.vector] using H

/-- The actual product density keeps the selected coefficient orientation at minus t. -/
def density {κ ι : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) (t : ℝ) : ℂ :=
  ((ActualFrickeDensity.actualDensity χ t*(SpectralTest.lowTest T (t:ℂ)).re:ℝ):ℂ)*
    (OriginalFrickeCommonBessel.heckePolynomial χ s a n t*
      conj (OriginalFrickeCommonBessel.heckePolynomial χ u b m t))

variable {κ ι : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
    (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) (hm : ∀j,0<m j)

/-- Actual two-family selected inner product equals the literal complex density almost everywhere. -/
lemma product_ae (hχ : χ^2≠1) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hnN : ∀i,n i≤N) (hmM : ∀j,m j≤M) :
    (fun t => inner ℂ (OriginalFrickeChannel.standardTransform χ hχ
      (OriginalLowTestHilbert.vector T hT χ u b m hm) t)
      (OriginalFrickeChannel.standardTransform χ hχ (OriginalLowTestHilbert.vector T hT χ s a n hn) t)) =ᵐ[volume]
        density T χ s a n u b m := by
  filter_upwards [standard_ae T hT χ hχ s a n hn N hN hnN,
    standard_ae T hT χ hχ u b m hm M hM hmM] with t hF hG
  rw [hF,hG,RCLike.inner_apply]
  simp only [←mul_assoc]
  rw [mul_right_comm (conj _) _ (OriginalPoincareBessel.transform _ _ _),
    mul_right_comm (conj _) _ (OriginalPoincareBessel.transform _ _ _),
    BilinearCoefficientAlgebra.fourier_factor]
  unfold density ActualFrickeDensity.actualDensity
  rw [←normalization T hT t]
  have hc : Real.cosh (Real.pi*t)≠0 := (Real.cosh_pos _).ne'
  congr 2
  field_simp

include hT hn hm in
/-- Absolute integrability follows from the actual Hilbert channel, for independent families. -/
lemma integrable_density (hχ : χ^2≠1) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hnN : ∀i,n i≤N) (hmM : ∀j,m j≤M) : Integrable (density T χ s a n u b m) :=
  (OriginalFrickeChannel.integrable_inner χ hχ
    (OriginalLowTestHilbert.vector T hT χ u b m hm)
    (OriginalLowTestHilbert.vector T hT χ s a n hn)).congr
      (product_ae T hT χ s a n hn u b m hm hχ N M hN hM hnN hmM)

/-- Actual even canonical cusp product with the ordinary-and-exceptional low harmonic weight. -/
def cusp (B : Basis χ) (j : B.ι) : ℂ :=
  if B.parity j=1 then
    ((‖OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) 1‖^2*
      OriginalLowSpectralWeight.weight T (B.lam j):ℝ):ℂ)*
      (OriginalCuspCommonCoefficient.polynomial χ (B.vector j) (B.lam j) (B.he j) s a n*
        conj (OriginalCuspCommonCoefficient.polynomial χ (B.vector j) (B.lam j) (B.he j) u b m))
  else 0

/-- No nonvanishing premise is used when converting actual Fourier products to normalized ones. -/
lemma cusp_eq (B : Basis χ) (j : B.ι) :
    OriginalEvenBilinear.cuspProduct B (OriginalLowTestHilbert.vector T hT χ s a n hn)
      (OriginalLowTestHilbert.vector T hT χ u b m hm) j=cusp T χ s a n u b m B j := by
  classical
  unfold OriginalEvenBilinear.cuspProduct cusp
  split_ifs
  · rw [OriginalLowCuspGram.coefficient_eq T hT χ s a n hn B.e B.lam
      (fun j => (B.positive j).le) B.hd B.he B.μ B.laws j,
      OriginalLowCuspGram.coefficient_eq T hT χ u b m hm B.e B.lam
      (fun j => (B.positive j).le) B.hd B.he B.μ B.laws j,
      BilinearCoefficientAlgebra.fourier_factor,OriginalLowSpectralWeight.norm_sq T hT (B.positive j)]
    rfl
  · rfl

include hT hn hm in
/-- The full even normalized cusp product series is absolutely convergent. -/
lemma summable_cusp (B : Basis χ) : Summable (fun j => ‖cusp T χ s a n u b m B j‖) := by
  simpa only [cusp_eq T hT χ s a n hn u b m hm] using
    OriginalEvenBilinear.summable_norm B (OriginalLowTestHilbert.vector T hT χ s a n hn)
      (OriginalLowTestHilbert.vector T hT χ u b m hm)

/-- Genuine bilinear even trace formula with independent families and actual residual pairing. -/
theorem identity (B : Basis χ) (hχ : χ^2≠1) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hnN : ∀i,n i≤N) (hmM : ∀j,m j≤M) :
    OriginalLowBilinearGeometry.geometry T χ s a n u b m=
      (∑'j,cusp T χ s a n u b m B j)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,density T χ s a n u b m t)+
      inner ℂ (OriginalFrickeChannelParseval.residual χ hχ
        (evenPart χ (OriginalLowTestHilbert.vector T hT χ u b m hm)))
        (OriginalFrickeChannelParseval.residual χ hχ
          (evenPart χ (OriginalLowTestHilbert.vector T hT χ s a n hn))) := by
  have H := OriginalEvenBilinear.identity B hχ
    (OriginalLowTestHilbert.vector T hT χ s a n hn) (OriginalLowTestHilbert.vector T hT χ u b m hm)
  rw [OriginalLowBilinearGeometry.same_inner T hT χ s a n hn u b m hm,
    OriginalLowBilinearGeometry.opposite_inner T hT χ s a n hn u b m hm] at H
  simpa only [OriginalLowBilinearGeometry.geometry,cusp_eq T hT χ s a n hn u b m hm,
    integral_congr_ae (product_ae T hT χ s a n hn u b m hm hχ N M hN hM hnN hmM)] using H

end DirichletWeylBound.OriginalLowBilinearSpectrum
