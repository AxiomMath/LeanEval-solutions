module

public import LeanEval.Ore.Basic
public import CFSG.Blueprint.Catalog
public import CFSG.LieType.Ree.ReeGenericPerfect
public import CFSG.LieType.Ree.SmallReeCenterTrivial
public import CFSG.LieType.Ree.FixedSubgroupData

/-!
# Transfer of Ore's conjecture to the derived central quotient

`ore_derivedCentralQuotient`: if `H` is perfect with trivial centre and every element of `H` is a
commutator, the same holds for `DerivedCentralQuotient H`. `ore_derivedCentralQuotient_reeG2`
specialises this to the Ree fixed group (the TauCeti carrier of `²G₂`), using the identification
`reeGamma = reeFixedGroup`, perfectness and trivial centre from the Ree library.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.LieType.Ree

/-- Ore for `⁅H,H⁆ / Z` when `H` is perfect with trivial centre and Ore holds for `H`. -/
theorem ore_derivedCentralQuotient {M : Type} [Group M] (H : Subgroup M)
    (hc : _root_.commutator H = ⊤) (hz : Subgroup.center H = ⊥)
    (h : commutatorSet H = Set.univ) :
    commutatorSet (DerivedCentralQuotient H) = Set.univ := by
  have hH : ⁅H, H⁆ = H := by
    rw [← Subgroup.map_subtype_commutator, hc, Subgroup.map_top, Subgroup.range_subtype]
  let e : ↥⁅H, H⁆ ≃* H := MulEquiv.subgroupCongr hH
  have h1 : commutatorSet ↥⁅H, H⁆ = Set.univ := commutatorSet_eq_univ_of_mulEquiv e h
  refine commutatorSet_eq_univ_of_surjective (QuotientGroup.mk' (Subgroup.center ↥⁅H, H⁆))
    (QuotientGroup.mk'_surjective _) h1

/-- Ore for the carrier of `²G₂(3^(2a+1))` follows from Ore for the Chevalley-style fixed group `Γ`. -/
theorem ore_derivedCentralQuotient_reeG2 (a : ℕ) (ha : 1 ≤ a) (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime]
    (hK : Nat.card K = 3 ^ (2 * a + 1))
    (h : commutatorSet (ReeTag.G2.reeGamma K a) = Set.univ) :
    commutatorSet (DerivedCentralQuotient
      (reeFixedGroup .G2 K reeG2Perm fun i => if i ∈ reeG2Long then 3 ^ a else 3 ^ (a + 1))) =
      Set.univ := by
  have hΓ := ReeTag.reeGamma_eq_reeFixedGroup (t := ReeTag.G2) (K := K) (a := a)
  have hc := (ReeTag.ree_generic_fixed_group_perfect ReeTag.G2 a ha K hK).2.1
  have hz := (small_Ree_fixed_group_center_trivial a K hK).1
  have e : reeFixedGroup .G2 K reeG2Perm (fun i => if i ∈ reeG2Long then 3 ^ a else 3 ^ (a + 1)) =
      ReeTag.G2.reeGamma K a := hΓ.symm
  rw [e]
  exact ore_derivedCentralQuotient _ hc hz h

end CFSG.LeanEval.Ore
