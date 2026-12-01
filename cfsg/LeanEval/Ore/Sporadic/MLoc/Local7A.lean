module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.NormSplit
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenHe
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenHeRec
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenHeE8
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMSevenTwoB
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSeven
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus
public import CFSG.Sporadic.Schreier.PairHePairs
public import CFSG.Sporadic.HeldB.CertPBridge
public import CFSG.Sporadic.HeldB.CertPChain

/-!
# H-split for 7A: `C(dG) = 7 × He`

`He ≤ C(dG)` is the corpus embedding `tabMSeven_he_le_cent_dG`; `|C(dG)| ≤ 7 |He|` is
`centSevenA_of_bounds`; the normaliser element is the corpus word `ratDW` (`rat_dG : c dG c⁻¹ = dG³`).
Since `|Out He| ≤ 2`, `c²` acts on `He` as an inner automorphism, and `NormSplit` applies.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

attribute [local instance] commutatorElement

open CFSG.Monster.Generated CFSG.Blueprint CFSG.Open
open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMSeven
open CFSG.AGLEmbedding.Norton.MON5_7
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus

set_option maxRecDepth 20000 in
/-- every element of `C(dG)` is a commutator in `Gmat`, given Ore for `He`. -/
theorem local_of_7A (hHe : commutatorSet NativeSporadic.He = Set.univ) :
    ∀ g ∈ Subgroup.centralizer ({dG} : Set Gmat), g ∈ commutatorSet Gmat := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hHk, ⟨e⟩⟩ := tabMSeven_he_le_cent_dG
  set H : Subgroup Gmat := Subgroup.closure ({heAG, heBG} : Set Gmat) with hH
  obtain ⟨hcls, h2A, h2B, hG5⟩ := gmat_seven_bounds
  have hbound : Nat.card ↥(Subgroup.centralizer ({dG} : Set Gmat)) ≤ 7 * 4030387200 :=
    centSevenA_of_bounds hePE8 hcls h2A h2B hG5 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_dG hHk e
  have hcard : Nat.card ↥H = 4030387200 :=
    (Nat.card_congr e.toEquiv).trans CFSG.Sporadic.HeldB.card_heP
  haveI : IsSimpleGroup ↥CFSG.Sporadic.HeldB.heP := CFSG.Sporadic.HeldB.heP_simple
  haveI : IsSimpleGroup ↥H := MulEquiv.isSimpleGroup e
  let φ : ↥H ≃* NativeSporadic.He := e.trans CFSG.Sporadic.HeldB.heEquivP.symm
  have hnp : ¬ (Nat.card ↥H).Prime := by rw [hcard]; norm_num
  obtain ⟨c, hc⟩ := rat_dG
  have ho7 : orderOf dG = 7 := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_dG
  have htK : ∀ k ∈ H, dG * k = k * dG := fun k hk =>
    (Subgroup.mem_centralizer_singleton_iff.1 (hHk hk)).symm
  have hZ : ∀ k ∈ H, (∀ x ∈ H, k * x = x * k) → k = 1 := by
    intro k hk hc'
    have := CFSG.LeanEval.Ore.MSplit.eq_one_of_central_of_simple hnp ⟨k, hk⟩
      fun x => Subtype.ext (hc' x x.2)
    exact congrArg Subtype.val this
  have hcard' : Nat.card ↥(Subgroup.centralizer ({dG} : Set Gmat)) ≤ 7 * Nat.card ↥H := by
    rw [hcard]; exact hbound
  have hOre : ∀ k ∈ H, ∃ a ∈ H, ∃ b ∈ H, ⁅a, b⁆ = k := by
    intro k hk
    have h1 : φ ⟨k, hk⟩ ∈ commutatorSet NativeSporadic.He := by rw [hHe]; trivial
    obtain ⟨x, y, hxy⟩ := mem_commutatorSet_iff.1 h1
    refine ⟨(φ.symm x : Gmat), (φ.symm x).2, (φ.symm y : Gmat), (φ.symm y).2, ?_⟩
    have h2 : φ.symm ⁅x, y⁆ = ⟨k, hk⟩ := by rw [hxy]; simp
    have h3 := congrArg Subtype.val h2
    rw [map_commutatorElement] at h3
    exact h3
  have hOut := CFSG.Sporadic.Schreier.AT_He_Schreier.1
  exact @CFSG.LeanEval.Ore.MSplit.centralizer_subset_commutatorSet_of_normalizer Gmat _ _ dG 7
    Nat.prime_seven ho7 H htK hZ hcard' hOre NativeSporadic.He Units.instGroup φ hOut c 3
    (by norm_num) (by norm_num) (by norm_num) hc

end CFSG.LeanEval.Ore.M
