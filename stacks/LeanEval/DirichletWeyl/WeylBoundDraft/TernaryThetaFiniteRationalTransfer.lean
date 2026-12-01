module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRationalSplitGaussian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaFiniteRationalTransfer
open UpperHalfPlane TernaryThetaEffectiveOrbits TernaryThetaRationalSplitConjugacy
variable {q : ℕ} [NeZero q]

/-- The complete literal finite source: all actual effective orbits and conjugated character weights. -/
def transfer (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z : ℍ) : ℂ :=
  ∑o : Orbits (q*q) 0 1,star (χ (o.out.val 0:ZMod q))*F (real o.out • z)

lemma star_transfer (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z : ℍ) :
    star (transfer χ F z)=
      ∑o : Orbits (q*q) 0 1,χ (o.out.val 0:ZMod q)*star (F (real o.out • z)) := by
  simp [transfer,star_mul,mul_comm]

lemma continuous (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) :
    Continuous (transfer χ F) := by
  apply continuous_finsetSum
  intro o _
  exact continuous_const.mul (hF.comp (TernaryThetaRationalSplitGaussian.continuous_action o.out))

end DirichletWeylBound.TernaryThetaFiniteRationalTransfer
