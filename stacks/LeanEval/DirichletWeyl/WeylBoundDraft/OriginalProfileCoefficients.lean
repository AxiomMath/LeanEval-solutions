module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubicSpectralBasis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalProfileCoefficients
open Complex MeasureTheory Set CompactQuotientL2 OriginalCubicSpectralBasis UniversalKernelCubicBound
open scoped ComplexConjugate

/-- A single genuine noncompact Poincare vector, with the actual Fricke character twist. -/
def vector {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0<n)
    (F : ℝ→ℂ) (hF : Continuous F) : DomainL2 q :=
  conj (χ (n:ZMod q)) • OriginalNoncompactPoincare.vector χ n hn
    (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)

variable (F : ℝ→ℂ) (hF : Continuous F) (hFm : Integrable (momentDensity F))
    {CF : ℝ} (hCF : 0≤CF) (hFb : ∀r,‖F r‖≤CF*Real.exp r)
    (heF : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0<n)

include hFm hCF hFb heF in
/-- True original cusp coefficient with canonical normalized Hecke factor, including rho(1)=0. -/
lemma cusp_coefficient (B : Basis χ) (j : B.ι)
    (hi : IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (Complex.sqrt (1/4-(B.lam j:ℂ))) 1 y)) (Ioi 0)) :
    OriginalPoincareParseval.coefficient χ B.e (vector χ n hn F hF) j=
      conj (OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) 1)*
        OriginalPoincareBessel.transform (Complex.sqrt (1/4-(B.lam j:ℂ))) 1 (LogSchwartzSeed.seed F)*
        OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) n := by
  have H := OriginalNoncompactSpectral.inner_eq_transform F hF hFm hCF hFb heF χ n hn
    (B.vector j).val (Complex.sqrt (1/4-(B.lam j:ℂ)))
    (OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) (n:ℤ))
    (OriginalHeckeCoefficients.coefficient_spec χ (B.vector j) (B.lam j) (B.he j) (n:ℤ)
      (by exact_mod_cast hn.ne')) hi
  change inner ℂ (B.vector j).val (conj (χ (n:ZMod q)) • _)=_
  rw [inner_smul_right,H]
  calc
    _ = conj (χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) (n:ℤ))*
        OriginalPoincareBessel.transform (Complex.sqrt (1/4-(B.lam j:ℂ))) 1 (LogSchwartzSeed.seed F) := by
      rw [map_mul];ring
    _ = _ := by
      rw [OriginalCuspCommonCoefficient.twisted_eq χ (B.vector j) (B.lam j) (B.he j)
        (fun r => B.μ r j) (B.laws j) n hn,map_mul,
        OriginalCuspCommonCoefficient.conj_coefficient χ (B.vector j) (B.lam j) (B.he j)
          (fun r => B.μ r j) (B.laws j) n hn]
      ring

include hFm hCF hFb heF in
/-- Actual selected coefficient for a single genuine profile, preserving the parameter minus t. -/
lemma standard_ae (hχ : χ^2≠1)
    (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    OriginalFrickeChannel.standardTransform χ hχ (vector χ n hn F hF) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (conj (EisensteinHecke.coefficient q χ (-t) n)*
          OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)) := by
  have H := OriginalNoncompactSpectral.standard_finite F hF hFm hCF hFb heF χ hχ
    ({()}:Finset Unit) (fun _ => 1) (fun _ => n) (fun _ => hn) n hn (fun _ => le_rfl) hi
  simpa only [OriginalNoncompactFiniteVector.value,OriginalFrickeCommonBessel.heckePolynomial,
    Finset.sum_singleton,one_mul,vector] using H

end DirichletWeylBound.OriginalProfileCoefficients
