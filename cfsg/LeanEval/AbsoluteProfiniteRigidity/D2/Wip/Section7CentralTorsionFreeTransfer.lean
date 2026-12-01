module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionRightHomSplit

@[expose] public section

/-!
# Transfer from a central torsion-free finite-index subgroup

The central-transfer argument needs no cyclicity assumption.  Torsion
freeness alone makes the power map occurring in transfer injective.
-/

namespace Submission.Section7CentralTorsionFreeTransfer

noncomputable section

/-- An infinite torsion-free finite-index subgroup contained in the center
forces the ambient abelianization to be infinite. -/
theorem abelianization_infinite_of_infinite_torsionFree_central_finiteIndex
    {G : Type*} [Group G]
    (C : Subgroup G) [C.FiniteIndex] [Infinite C] [IsMulTorsionFree C]
    (hcentral : C ≤ Subgroup.center G) :
    Infinite (Abelianization G) := by
  have hcenter : (Subgroup.center G).FiniteIndex :=
    Subgroup.finiteIndex_of_le hcentral
  letI : (Subgroup.center G).FiniteIndex := hcenter
  let t : G →* Subgroup.center G := MonoidHom.transferCenterPow G
  let r : C →* t.range := t.rangeRestrict.comp C.subtype
  have hn : (Subgroup.center G).index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  have hr : Function.Injective r := by
    intro x y hxy
    have ht : t (x : G) = t (y : G) :=
      congrArg Subtype.val hxy
    have ht' : ((t (x : G) : Subgroup.center G) : G) =
        ((t (y : G) : Subgroup.center G) : G) :=
      congrArg Subtype.val ht
    have hp : (x : G) ^ (Subgroup.center G).index =
        (y : G) ^ (Subgroup.center G).index := by
      simpa only [t, MonoidHom.transferCenterPow_apply] using ht'
    have hpC : x ^ (Subgroup.center G).index =
        y ^ (Subgroup.center G).index :=
      Subtype.ext hp
    have hcomm : Commute x y :=
      Subtype.ext ((Subgroup.mem_center_iff.mp (hcentral y.2) x))
    exact hcomm.eq_of_pow_eq_pow hn hpC
  have hrange : Infinite t.range := Infinite.of_injective r hr
  letI : Infinite t.range := hrange
  letI : IsMulCommutative t.range := by
    constructor
    constructor
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp a.1.2 (b : G)).symm
  letI : CommGroup t.range := IsMulCommutative.instCommGroup
  let q : Abelianization G →* t.range :=
    Abelianization.lift t.rangeRestrict
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨g, rfl⟩ := t.rangeRestrict_surjective z
    exact ⟨Abelianization.of g,
      Abelianization.lift_apply_of t.rangeRestrict g⟩
  exact Infinite.of_surjective q hq

end

end Submission.Section7CentralTorsionFreeTransfer
