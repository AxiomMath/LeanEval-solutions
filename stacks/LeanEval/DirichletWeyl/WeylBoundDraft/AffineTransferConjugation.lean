module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineFiniteRationalTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineTransferConjugation
open UpperHalfPlane TernaryThetaEffectiveOrbits TernaryThetaRationalSplitConjugacy
variable {q : ℕ} [NeZero q]

lemma star_transfer (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z : ℍ) :
    star (AffineFiniteRationalTransfer.transfer χ F z)=
      ∑o : Orbits (q*q) 0 1,AffineThetaFinite.indexed χ o.out.val*star (F (real o.out • z)) := by
  simp [AffineFiniteRationalTransfer.transfer,star_mul,mul_comm]

end DirichletWeylBound.AffineTransferConjugation
