module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.Trivial
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.PSL
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.PSU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.E7
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.E6
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.TwE6
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.Orth

/-!
# `δ*`: all tags together (node `qs-dstar-asm`)
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

universe u

open CFSG.Assembly.LowTwoRank

theorem tagLeaf_all (t : StatedLieTag) : TagLeaf.{u} t := by
  cases t
  exacts [tagLeaf_PSL, tagLeaf_PSU, tagLeaf_PSp, tagLeaf_POmegaOdd, tagLeaf_POmegaPlus,
    tagLeaf_POmegaMinus, tagLeaf_G2, tagLeaf_F4, tagLeaf_E6, tagLeaf_E7, tagLeaf_E8,
    tagLeaf_twistedE6, tagLeaf_trialityD4, tagLeaf_twistedB2, tagLeaf_twistedG2,
    tagLeaf_twistedF4, tagLeaf_Tits]

/-- One pair `(r, N)` for all tags. -/
theorem exists_uniform_tagLeaf : ∃ r N : ℕ, ∀ t : StatedLieTag,
    ∀ (X : Type) [Group X] (n p f : ℕ), CFSG.Models.LieModel X t n p f →
      ∀ (S : Type u) [Group S] [Finite S], NikolovSegal.KeyThm.IsQuasisimple S →
        (S ⧸ Subgroup.center S ≃* X) → N < Nat.card X → CentralCommGen r S := by
  choose r N h using fun t => tagLeaf_all.{u} t
  refine ⟨r .PSL + r .PSU + r .PSp + r .POmegaOdd + r .POmegaPlus + r .POmegaMinus + r .G2 +
      r .F4 + r .E6 + r .E7 + r .E8 + r .twistedE6 + r .trialityD4 + r .twistedB2 +
      r .twistedG2 + r .twistedF4 + r .Tits,
    N .PSL + N .PSU + N .PSp + N .POmegaOdd + N .POmegaPlus + N .POmegaMinus + N .G2 +
      N .F4 + N .E6 + N .E7 + N .E8 + N .twistedE6 + N .trialityD4 + N .twistedB2 +
      N .twistedG2 + N .twistedF4 + N .Tits, fun t X _ n p f hm S _ _ hq e hN => ?_⟩
  refine (h t X n p f hm S hq e ?_).mono ?_
  · cases t <;> omega
  · cases t <;> omega

end NikolovSegal.Quasisimple.DStarFam
