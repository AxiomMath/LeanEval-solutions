module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullProjectedThetaPrimeHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAffineThetaPrimeHecke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFullProjectedThetaPrimeHecke
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineIndex TernaryThetaAffineProjectedKernels FullProjectedThetaPrimeHecke
variable (p q : ℕ) [Fact p.Prime] [NeZero q] (hgood : ¬p∣2*q)

/-- Every actual original conductor-q² projected even component used in AffineVectorInverse. -/
lemma even_original (r : Residues (width (q*q)) (period (q*q))) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) (fun z=>even (q*q) r z τ) z=
      evenTarget p (q*q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) r z τ :=
  even_apply p (q*q) (OriginalAffineThetaPrimeHecke.coprime p q hgood)
    (OriginalAffineThetaPrimeHecke.odd_prime p q hgood) r z τ

/-- Every actual original conductor-q² projected odd component, with the unchanged normalization. -/
lemma odd_original (r : Residues (width (q*q)) (period (q*q))) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) (fun z=>odd (q*q) r z τ) z=
      oddTarget p (q*q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) r z τ :=
  odd_apply p (q*q) (OriginalAffineThetaPrimeHecke.coprime p q hgood)
    (OriginalAffineThetaPrimeHecke.odd_prime p q hgood) r z τ

/-- The genuine character-dependent original even kernel is the actual affine coordinate of this vector. -/
lemma even_character (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q))
      (fun z=>TernaryThetaAffineEvenFinite.normalized χ z τ) z=
      evenTarget p (q*q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) (residueIndex (q*q)) z τ := by
  simpa only [even_affine χ] using even_original p q hgood (residueIndex (q*q)) z τ

lemma odd_character (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q))
      (fun z=>TernaryThetaAffineOddFinite.normalized χ z τ) z=
      oddTarget p (q*q) (OriginalAffineThetaPrimeHecke.coprime p q hgood) (residueIndex (q*q)) z τ := by
  simpa only [odd_affine χ] using odd_original p q hgood (residueIndex (q*q)) z τ

end DirichletWeylBound.OriginalFullProjectedThetaPrimeHecke
