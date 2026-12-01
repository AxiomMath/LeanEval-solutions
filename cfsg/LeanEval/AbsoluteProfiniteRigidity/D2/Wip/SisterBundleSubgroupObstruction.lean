module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCyclicCovers
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleMappingTorus
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SubgroupObstruction

@[expose] public section

/-!
# The cyclic-cover torsion quotient as a Section 7 obstruction
-/

namespace Submission.SisterBundleSubgroupObstruction

open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open Submission.BianchiPresentationGenerators
open Submission.Section7SubgroupObstruction
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus

noncomputable section

/-- Any subgroup admitting the torsion quotient of a degree-at-least-three
cyclic sister cover has a finite quotient unavailable to the ambient Bianchi
group. -/
theorem hasNewFiniteQuotient_of_surjective_torsionQuotient
    (L : Subgroup PSL3) {d : ℕ} (hd : 3 ≤ d)
    (q : L →* TorsionQuotient d) (hq : Function.Surjective q) :
    HasNewFiniteQuotient L := by
  have hcard : 5 < Nat.card (TorsionQuotient d) :=
    torsionQuotient_natCard_gt_five hd
  have hnontrivial : Nontrivial (TorsionQuotient d) :=
    (@Finite.one_lt_card_iff_nontrivial (TorsionQuotient d)
      (torsionQuotient_finite hd)).mp (by omega)
  have hne : Nat.card (TorsionQuotient d) ≠ 3 := by omega
  exact @hasNewFiniteQuotient_of_finite_commutative_quotient
    L (TorsionQuotient d) inferInstance (torsionQuotient_finite hd)
      hnontrivial q hq hne

/-- A surjection onto a degree-at-least-three cyclic sister cover supplies
the canonical torsion quotient, hence a new finite quotient. -/
theorem hasNewFiniteQuotient_of_surjective_cyclicCover
    (L : Subgroup PSL3) {d : ℕ} (hd : 3 ≤ d)
    (r : L →* CyclicCoverGroup d) (hr : Function.Surjective r) :
    HasNewFiniteQuotient L := by
  exact hasNewFiniteQuotient_of_surjective_torsionQuotient L hd
    ((cyclicCoverTorsionHom d).comp r)
    ((cyclicCoverTorsionHom_surjective d).comp hr)

/-- In particular, every subgroup abstractly isomorphic to such a cyclic
cover has a finite quotient unavailable to the ambient Bianchi group. -/
theorem hasNewFiniteQuotient_of_cyclicCover_mulEquiv
    (L : Subgroup PSL3) {d : ℕ} (hd : 3 ≤ d)
    (e : L ≃* CyclicCoverGroup d) : HasNewFiniteQuotient L :=
  hasNewFiniteQuotient_of_surjective_cyclicCover L hd e.toMonoidHom
    e.surjective

end

end Submission.SisterBundleSubgroupObstruction
