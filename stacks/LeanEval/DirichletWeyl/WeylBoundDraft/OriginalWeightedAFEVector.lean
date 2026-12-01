module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalProfileCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowCanonical
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassSpectralOrderBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalWeightedAFEVector
open Complex MeasureTheory Set OriginalCubicSpectralBasis UniversalKernelCubicBound
open scoped ComplexConjugate
variable (T : ℝ) (hT : 0<T) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

/-- The genuine weighted original Poincare vector uses the actual inverse-KL logarithmic profile. -/
def vector (n : ℕ) (hn : 0<n) : CompactQuotientL2.DomainL2 q :=
  OriginalProfileCoefficients.vector χ n hn (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous

lemma energy : IntegrableOn (fun y:ℝ =>
    ‖LogSchwartzSeed.seed (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx) y‖^2/y^2) (Ioi 0) := by
  rw [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx]
  exact (OriginalKLAFEWeightedLow.isometry T hT χ j hj x hx).1

lemma moment : Integrable (momentDensity (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx)) :=
  AFEWeightedLowSeedExponential.integrable_moment T hT χ j hj x hx

include hT hj hx
/-- Actual absolute transform integrability in the entire order strip needed by cusp and channel. -/
lemma integrable_order (ν : ℂ) (hν : |ν.re|<1) :
    IntegrableOn (fun y => OriginalKLAFEWeightedLow.seed T χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile ν 1 y)) (Ioi 0) := by
  have hz : |(-I*ν).im|<1 := by
    simpa only [mul_im,neg_re,neg_im,I_re,I_im,neg_zero,zero_mul,neg_mul,one_mul,zero_add,abs_neg] using hν
  have H := OriginalKLExceptional.integrable_transform
    (AFEWeightedLowExceptional.continuous T hT χ j hj x hx)
    (AFEWeightedLowExceptional.spatial_moment T hT χ j hj x hx) (z:=-I*ν) hz
  have he : I*(-I*ν)=ν := by simp [←mul_assoc]
  simpa only [he,OriginalKLAFEWeightedLow.seed,OriginalKLSynthesisSeed.seed,AFEWeightedLowExceptional.synthesis] using H

lemma integrable_canonical {lam : ℝ} (hlam : 0≤lam) :
    IntegrableOn (fun y => OriginalKLAFEWeightedLow.seed T χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) 1 y)) (Ioi 0) :=
  integrable_order T hT χ j hj x hx _ ((MaassSpectralOrderBound.sqrt_bound hlam).trans_lt (by norm_num))

lemma integrable_real (t : ℝ) :
    IntegrableOn (fun y => OriginalKLAFEWeightedLow.seed T χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y)) (Ioi 0) :=
  integrable_order T hT χ j hj x hx _ (by simp)

variable [NeZero q]

/-- Actual original cusp coefficient carries the realized canonical weighted seed, without rho(1) division assumptions. -/
lemma cusp_coefficient (n : ℕ) (hn : 0<n) (B : Basis χ) (k : B.ι) :
    OriginalPoincareParseval.coefficient χ B.e (vector T hT χ j hj x hx n hn) k=
      conj (OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1)*
        OriginalPoincareBessel.transform (Complex.sqrt (1/4-(B.lam k:ℂ))) 1 (OriginalKLAFEWeightedLow.seed T χ j x)*
        OriginalHeckeNormalization.coefficient χ (B.vector k) (B.lam k) (B.he k) n := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ j hj x hx
  have hi := integrable_canonical T hT χ j hj x hx (B.positive k).le
  rw [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx] at hi
  have H := OriginalProfileCoefficients.cusp_coefficient
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous
    (moment T hT χ j hj x hx) hC hb (energy T hT χ j hj x hx) χ n hn B k hi
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,vector] using H

/-- The true selected weighted coefficient is identified almost everywhere, at the original minus-t orientation. -/
lemma standard_ae (n : ℕ) (hn : 0<n) (hχ : χ^2≠1) :
    OriginalFrickeChannel.standardTransform χ hχ (vector T hT χ j hj x hx n hn) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (conj (EisensteinHecke.coefficient q χ (-t) n)*
          OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAFEWeightedLow.seed T χ j x)) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ j hj x hx
  have hi (t:ℝ) := integrable_real T hT χ j hj x hx t
  simp only [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx] at hi
  have H := OriginalProfileCoefficients.standard_ae
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous
    (moment T hT χ j hj x hx) hC hb (energy T hT χ j hj x hx) χ n hn hχ hi
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,vector] using H

end DirichletWeylBound.OriginalWeightedAFEVector
