module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineThetaPrimeHecke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalAffineThetaPrimeHecke
open UpperHalfPlane AffinePrimeSupport AffinePrimeKernels AffinePrimeKernelReindex
open ActualAffineThetaPrimeHecke ThetaPrimeQuadraticFilter
variable (p q : ℕ) [Fact p.Prime]

lemma coprime (hgood : ¬p∣2*q) : p.Coprime (2*(q*q)) := by
  have hc := ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hgood
  have h2 := hc.of_dvd_right (dvd_mul_right 2 q)
  have hq := hc.of_dvd_right (dvd_mul_left q 2)
  exact h2.mul_right (hq.mul_right hq)

omit [Fact p.Prime] in
lemma odd_prime (hgood : ¬p∣2*q) : p≠2 := by
  intro he
  exact hgood (he ▸ dvd_mul_right 2 q)

/-- The original conductor-q² even kernel consumes the actual vector-family identity at residue1. -/
lemma even_original (hgood : ¬p∣2*q) (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q))
      (fun z=>TernaryThetaAffineEvenFinite.normalized χ z τ) z=
      (Real.sqrt p:ℂ)⁻¹*(even (q*q) ((residuePerm p (coprime p q hgood)).symm 1) z (up p τ)+
      (p:ℂ)⁻¹*(∑ b : ZMod (p^2),even (q*q) (residuePerm p (coprime p q hgood) 1) z (target (p^2) b τ))+
      evenTwist (N:=q*q) p 1 z τ) := by
  simpa only [AffinePrimeKernels.even_original χ] using
    even_apply p (coprime p q hgood) 1 (odd_prime p q hgood) z τ

lemma odd_original [NeZero q] (hgood : ¬p∣2*q) (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q))
      (fun z=>TernaryThetaAffineOddFinite.normalized χ z τ) z=
      (Real.sqrt p:ℂ)⁻¹*((p:ℂ)⁻¹*odd (q*q) ((residuePerm p (coprime p q hgood)).symm 1) z (up p τ)+
      (∑ b : ZMod (p^2),odd (q*q) (residuePerm p (coprime p q hgood) 1) z (target (p^2) b τ))+
      oddTwist (N:=q*q) p 1 z τ) := by
  simpa only [AffinePrimeKernels.odd_original χ] using
    odd_apply p (coprime p q hgood) 1 (odd_prime p q hgood) z τ

end DirichletWeylBound.OriginalAffineThetaPrimeHecke
