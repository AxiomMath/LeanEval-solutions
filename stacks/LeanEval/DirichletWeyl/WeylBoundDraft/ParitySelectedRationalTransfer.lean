module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaParitySelectedFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiniteRationalTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ParitySelectedRationalTransfer
open UpperHalfPlane Matrix TernaryTraceZero TernaryThetaEffectiveOrbits
open TernaryThetaFiniteSplitOrbits TernaryThetaRationalSplitConjugacy
open TernaryThetaParitySelectedFinite
variable {q : ℕ}

/-- On the genuine norm-one fiber, the selected integral lattice is exactly class zero. -/
lemma selected_iff (w : Fiber (q*q) 0 1) :
    IntegralSplitParity.selected (embedding w).val ↔ parity w=0 := by
  rw [←integral_conjugate,IntegralSplitParity.selected_conjugate_iff]
  rcases parity_cases w with h|h <;> simp [h,IntegralSplitParity.selected]

lemma indexed_parity (χ : DirichletCharacter ℂ q) (w : Fiber (q*q) 0 1) :
    indexed χ w.val=if parity w=0 then χ (w.val 0:ZMod q) else 0 := by
  rw [indexed_eq]
  change (if IntegralSplitParity.selected (embedding w).val then _ else _)=_
  simp only [selected_iff]

variable [NeZero q]

/-- All effective norm-one orbits with the literal refined finite coefficient. -/
def transfer (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z : ℍ) : ℂ :=
  ∑o : Orbits (q*q) 0 1,star (indexed χ o.out.val)*F (real o.out • z)

lemma star_transfer (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z : ℍ) :
    star (transfer χ F z)=
      ∑o : Orbits (q*q) 0 1,indexed χ o.out.val*star (F (real o.out • z)) := by
  simp [transfer,star_mul,mul_comm]

lemma continuous (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) :
    Continuous (transfer χ F) := by
  apply continuous_finsetSum
  intro o _
  exact continuous_const.mul (hF.comp (TernaryThetaRationalSplitGaussian.continuous_action o.out))

end DirichletWeylBound.ParitySelectedRationalTransfer
