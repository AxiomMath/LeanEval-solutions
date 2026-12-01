module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7TorsionFreeConjugationRank

@[expose] public section

/-!
# The fixed torsion-free class of a fifth power

If `g⁵` lies in a normal subgroup, its class in the torsion-free
abelianization is fixed by conjugation by `g`.  A homomorphism to the
infinite cyclic group that detects `g⁵` proves that this class is nonzero.
-/

open Group

namespace Submission.Section7FifthPowerFixedClass

open Submission.Section7BettiHomology
open Submission.Section7TorsionFreeConjugationRank

noncomputable section

/-- A fifth power, regarded as an element of the given normal subgroup. -/
def fifthPowerElement {G : Type*} [Group G]
    (C : Subgroup G) (g : G) (hg5 : g ^ 5 ∈ C) : C :=
  ⟨g ^ 5, hg5⟩

/-- The torsion-free first-homology class represented by a fifth power. -/
def fifthPowerTorsionFreeClass {G : Type*} [Group G]
    (C : Subgroup G) (g : G) (hg5 : g ^ 5 ∈ C) :
    TorsionFreeIntegralHomology C :=
  QuotientAddGroup.mk' (AddCommGroup.torsion
    (Additive (Abelianization C)))
      (Additive.ofMul (Abelianization.of (fifthPowerElement C g hg5)))

/-- Conjugation by an element fixes the torsion-free class of its fifth
power. -/
theorem fifthPowerTorsionFreeClass_fixed
    {G : Type*} [Group G]
    (C : Subgroup G) [C.Normal] (g : G) (hg5 : g ^ 5 ∈ C) :
    AddEquiv.toMultiplicative.symm
        (torsionFreeConjugationAction C g)
        (fifthPowerTorsionFreeClass C g hg5) =
      fifthPowerTorsionFreeClass C g hg5 := by
  change torsionQuotientEquiv
      (MulAut.conjNormal g).abelianizationCongr.toAdditive
        (fifthPowerTorsionFreeClass C g hg5) =
      fifthPowerTorsionFreeClass C g hg5
  change
    (↑((MulAut.conjNormal (H := C) g).abelianizationCongr.toAdditive
      (Additive.ofMul
        (Abelianization.of (fifthPowerElement C g hg5)))) :
      TorsionFreeIntegralHomology C) =
    ↑(Additive.ofMul
      (Abelianization.of (fifthPowerElement C g hg5)))
  apply congrArg (QuotientAddGroup.mk'
    (AddCommGroup.torsion (Additive (Abelianization C))))
  apply Additive.toMul.injective
  change (MulAut.conjNormal (H := C) g).abelianizationCongr
      (Abelianization.of (fifthPowerElement C g hg5)) =
    Abelianization.of (fifthPowerElement C g hg5)
  rw [abelianizationCongr_of]
  apply congrArg Abelianization.of
  apply Subtype.ext
  change g * g ^ 5 * g⁻¹ = g ^ 5
  group

/-- Any infinite-cyclic character detecting the fifth power also detects
its class after quotienting the abelianization by torsion. -/
theorem fifthPowerTorsionFreeClass_ne_zero
    {G : Type*} [Group G]
    (C : Subgroup G) (g : G) (hg5 : g ^ 5 ∈ C)
    (d : C →* Multiplicative ℤ)
    (hd : d (fifthPowerElement C g hg5) ≠ 1) :
    fifthPowerTorsionFreeClass C g hg5 ≠ 0 := by
  intro hzero
  have htorsion :
      Additive.ofMul
          (Abelianization.of (fifthPowerElement C g hg5)) ∈
        AddCommGroup.torsion (Additive (Abelianization C)) := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact hzero
  let dAb : Abelianization C →* Multiplicative ℤ :=
    Abelianization.lift d
  let dAdd : Additive (Abelianization C) →+ ℤ :=
    MonoidHom.toAdditive dAb
  have htargetTorsion :
      dAdd (Additive.ofMul
        (Abelianization.of (fifthPowerElement C g hg5))) ∈
          AddCommGroup.torsion ℤ :=
    (AddCommGroup.le_comap_torsion dAdd) htorsion
  have htargetBot : AddCommGroup.torsion ℤ = ⊥ :=
    AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance
  rw [htargetBot, AddSubgroup.mem_bot] at htargetTorsion
  change (d (fifthPowerElement C g hg5)).toAdd = 0 at htargetTorsion
  apply hd
  apply Multiplicative.toAdd.injective
  exact htargetTorsion

/-- The fifth power supplies the fixed nonzero vector required by the
order-five rational-rank argument. -/
theorem fifthPowerTorsionFreeClass_fixed_and_ne_zero
    {G : Type*} [Group G]
    (C : Subgroup G) [C.Normal] (g : G) (hg5 : g ^ 5 ∈ C)
    (d : C →* Multiplicative ℤ)
    (hd : d (fifthPowerElement C g hg5) ≠ 1) :
    fifthPowerTorsionFreeClass C g hg5 ≠ 0 ∧
      AddEquiv.toMultiplicative.symm
          (torsionFreeConjugationAction C g)
          (fifthPowerTorsionFreeClass C g hg5) =
        fifthPowerTorsionFreeClass C g hg5 :=
  ⟨fifthPowerTorsionFreeClass_ne_zero C g hg5 d hd,
    fifthPowerTorsionFreeClass_fixed C g hg5⟩

end

end Submission.Section7FifthPowerFixedClass
