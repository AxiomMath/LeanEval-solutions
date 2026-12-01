module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.Split
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeCMain
public import CFSG.HardMathSupport.Dickson.BMRows.M13Rows
public import CFSG.RankThree.PartOne.CTP.SporadicOrders
public import CFSG.Milestones.FAM_Th_simplicity

/-!
# H-split for 3C: `C(t3C) = 3 × Th`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Blueprint CFSG.Open
open CFSG.HardMathSupport.Dickson.I271

/-- Every element of `C(t)` is a commutator, for every `t` of class 3C, given Ore for `Th`. -/
theorem local_of_Is3C (hTh : commutatorSet NativeSporadic.Th = Set.univ) {t : Gmat}
    (ht : Is3C t) : ∀ g ∈ Subgroup.centralizer ({t} : Set Gmat), g ∈ commutatorSet Gmat := by
  obtain ⟨ht3, α, hα2, hαc, hαt, ⟨e⟩⟩ := ht
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨⟨_, eM⟩⟩ := CFSG.HardMathSupport.Dickson.BMRows.exists_M_equivs
  have hC : CentThreeC Gmat := CentThreeC.of_equiv eM centThreeC_M
  have hcard : Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) ≤ 3 * 90745943887872000 :=
    hC t α ht3 hα2 hαc hαt ⟨e⟩
  have hs : IsSimpleGroup
      ↥(Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({t} : Set Gmat)) :=
    @MulEquiv.isSimpleGroup _ _ NativeSporadic.Th Units.instGroup
      CFSG.Milestones.fam_th_simplicity e
  haveI : IsSimpleGroup NativeSporadic.Th := CFSG.Milestones.fam_th_simplicity
  have hcT : Nat.card NativeSporadic.Th = 90745943887872000 := CFSG.RankThree.PartOne.CTP.card_Th
  have hnp : ¬ (Nat.card NativeSporadic.Th).Prime := by rw [hcT]; norm_num
  exact @CFSG.LeanEval.Ore.MSplit.centralizer_subset_commutatorSet_of_inverted Gmat _ _ t α 3
    Nat.prime_three (by norm_num) ht3 hαt NativeSporadic.Th Units.instGroup e
    CFSG.Milestones.fam_th_simplicity hnp hTh (by rw [hcT]; exact hcard)

end CFSG.LeanEval.Ore.M
