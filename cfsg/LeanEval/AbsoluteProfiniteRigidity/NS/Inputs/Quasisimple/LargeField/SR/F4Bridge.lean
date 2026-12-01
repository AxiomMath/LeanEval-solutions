module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Iface
public import CFSG.Adapters.ExceptionalCatalogReverse
public import CFSG.LieType.Ree.LargeReeCenterTrivial
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Catalog
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.AmbientGroup
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Node `lf-SR-F4-bridge`: catalogue carrier `d.Group` of `²F₄(q)` versus `ReeTag.F4.reeGamma K a`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open TauCeti CFSG.LieType.Ree CFSG.Blueprint CFSG.TauCetiBridge

instance instCharPGaloisFieldF4 (n : ℕ) : CharP (GaloisField 2 n) ReeTag.F4.prime :=
  inferInstanceAs (CharP (GaloisField 2 n) 2)

theorem f4_derivedCentralQuotient_equiv {a : ℕ} {K : Type} [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (ha : 1 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Nonempty (CFSG.Blueprint.DerivedCentralQuotient (ReeTag.F4.reeGamma K a) ≃*
      ReeTag.F4.reeGamma K a) := by
  have hcomm := (ReeTag.ree_generic_fixed_group_perfect .F4 a ha K hK).2.1
  have hD : ⁅ReeTag.F4.reeGamma K a, ReeTag.F4.reeGamma K a⁆ = ReeTag.F4.reeGamma K a := by
    rw [← Subgroup.map_subtype_commutator, hcomm, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  let e₁ : ↥⁅ReeTag.F4.reeGamma K a, ReeTag.F4.reeGamma K a⁆ ≃* ReeTag.F4.reeGamma K a :=
    MulEquiv.subgroupCongr hD
  have hZ : Subgroup.center ↥⁅ReeTag.F4.reeGamma K a, ReeTag.F4.reeGamma K a⁆ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : e₁ z ∈ Subgroup.center (ReeTag.F4.reeGamma K a) :=
      Subgroup.mem_center_iff.2 fun g => by
        obtain ⟨y, rfl⟩ := e₁.surjective g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz y]
    rw [ReeTag.large_Ree_fixed_group_center_trivial a K hK, Subgroup.mem_bot] at hz'
    exact Subgroup.mem_bot.2 (e₁.injective (hz'.trans (map_one e₁).symm))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans (QuotientGroup.quotientBot.trans e₁)⟩

/-- (`lf-SR-F4-bridge`) For `d` of type `²F₄(2^{2m+1})` (`m ≥ 1`) there are a finite field `K`
with `2^{2m+1}` elements and `d.Group ≃* ReeTag.F4.reeGamma K m`. -/
theorem sr_f4_bridge (d : ValidLieTypeIndex) (hd : ∃ m, d.1 = .reeF4 m) :
    ∃ (a : ℕ) (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K ReeTag.F4.prime),
      1 ≤ a ∧ Nat.card K = 2 ^ (2 * a + 1) ∧ Nat.card K = d.fieldOrder ∧
        Nonempty (ReeTag.F4.reeGamma K a ≃* d.Group) := by
  obtain ⟨m, hm⟩ := hd
  obtain ⟨x, hv⟩ := d
  obtain rfl : x = .reeF4 m := hm
  have hm1 : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hcard : Nat.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) :=
    GaloisField.card 2 (2 * m + 1) (by omega)
  refine ⟨m, GaloisField 2 (2 * m + 1), inferInstance, inferInstance, inferInstance, hm1, hcard,
    ?_, ?_⟩
  · rw [hcard]
    simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_reeF4]
  · have : CharP (GaloisField 2 (2 * m + 1)) 2 := inferInstance
    have hhalf : (ReeF4LieIndex.of m hv).toSuzukiReeIndex.halfExponent = m :=
      SuzukiReeIndex.halfExponent_reeF4 m hv
    have hc : Nat.card (GaloisField 2 (2 * m + 1)) =
        2 ^ (2 * (ReeF4LieIndex.of m hv).toSuzukiReeIndex.halfExponent + 1) := by
      rw [hhalf]; exact hcard
    obtain ⟨e₁⟩ := reeF4_candidate_equiv_of_card (ReeF4LieIndex.of m hv) hc
    rw [hhalf] at e₁
    obtain ⟨g⟩ := f4_derivedCentralQuotient_equiv (K := GaloisField 2 (2 * m + 1)) hm1 hcard
    have hH := ReeTag.reeGamma_eq_reeFixedGroup (t := .F4) (K := GaloisField 2 (2 * m + 1))
      (a := m)
    have n0 : CFSG.Blueprint.DerivedCentralQuotient (ReeTag.F4.reeGamma
        (GaloisField 2 (2 * m + 1)) m) ≃*
        FixedPointCandidate (ReeF4.reeF (GaloisField 2 (2 * m + 1)) m) := by
      rw [hH]
      exact CFSG.TauCetiBridge.ReeF4.nativeModelEquiv m
    exact ⟨g.symm.trans (n0.trans e₁.symm)⟩

end NikolovSegal.Quasisimple.LargeField.SR
