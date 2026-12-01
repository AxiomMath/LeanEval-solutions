module

public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Bridge
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Lie.ReeG2.Transfer
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.AmbientGroup

/-!
# Transfer for `²F₄`: carrier group to fixed group

Ore for the TauCeti/CFSG carrier of `²F₄(2^(2m+1))` follows from Ore for the concrete fixed group
`reeFixed F₄ K m ≤ F₄(K)`, via the isomorphisms of the derived-central-quotient candidate with
`reeGamma` (the fixed group is perfect with trivial centre for `m ≥ 1`).
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti CFSG.TauCetiBridge.ReeF4 CFSG.LieType.Ree CFSG.Blueprint.Chevalley
  CFSG.RankThree.PartTwo.Census.Carrier.ReeF4

/-- Ore for the carrier of `²F₄(2^(2m+1))` follows from Ore for the fixed group `reeFixed F₄ K m ≤ F₄(K)`. -/
theorem ore_of_reeGamma_F4 (m : ℕ) (hv : (.reeF4 m : LieTypeIndex).Valid)
    (hm : 1 ≤ m)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime],
      Nat.card K = 2 ^ (2 * m + 1) → commutatorSet (reeFixed ReeTag.F4 K m) = Set.univ) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩) = Set.univ := by
  set d := ReeF4LieIndex.of m hv
  have hhalf : d.toSuzukiReeIndex.halfExponent = m := SuzukiReeIndex.halfExponent_reeF4 m hv
  set K := d.1.fixedField
  have hfin : ∀ d : ReeF4LieIndex, Finite d.1.fixedField := fun _ => inferInstance
  have hchar : ∀ d : ReeF4LieIndex, CharP d.1.fixedField 2 := fun _ => inferInstance
  have := hfin d
  have : CharP d.1.fixedField ReeTag.F4.prime := hchar d
  have hK : Nat.card K = 2 ^ (2 * m + 1) := by
    have := card_fixedField_reeF4 d
    rwa [hhalf] at this
  obtain ⟨e₁⟩ := nonempty_candidate_equiv_reeF4 d
  rw [hhalf] at e₁
  let e₂ : ↥(reeFixed ReeTag.F4 K m) ≃* ↥(ReeTag.F4.reeGamma K m) :=
    ((reeFixed ReeTag.F4 K m).equivMapOfInjective (adjointGroup ReeTag.F4.tag K).subtype
      Subtype.val_injective).trans
      (MulEquiv.subgroupCongr LargeReeInvolution.map_reeFixed_eq_reeGamma)
  have hperf := (ReeTag.ree_generic_fixed_group_perfect .F4 m hm K hK).2.1
  have hcen := ReeTag.large_Ree_fixed_group_center_trivial m K hK
  let e₃ : FixedPointCandidate (reeF K m) ≃* ↥(ReeTag.F4.reeGamma K m) :=
    (TauCeti.DerivedCentralQuotient.congr e₂).trans
      (derivedCentralQuotientEquivOfPerfect hperf hcen)
  let e₀ : ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩ ≃* FixedPointCandidate d.steinberg := MulEquiv.refl _
  exact commutatorSet_eq_univ_of_mulEquiv ((e₀.trans (e₁.trans e₃)).trans e₂.symm) (h K hK)

end CFSG.LeanEval.Ore
