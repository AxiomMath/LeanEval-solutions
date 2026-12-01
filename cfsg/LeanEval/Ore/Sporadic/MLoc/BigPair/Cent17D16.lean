module

public import LeanEval.Ore.GroupTheory.Centralizer
public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block13_17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Gmat
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! `cent17_not_dvd_16` (leaf of `P13_17.lean`) -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.Open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19

/-- an involution commuting with an element `y` of order `17` is `2A`, and then
`|C(α) ∩ C(y)| ≤ 136`. -/
theorem card_inf_cent17_le {α y : Gmat} (hα : orderOf α = 2) (hy : orderOf y = 17)
    (h : α * y = y * α) :
    Nat.card (Subgroup.centralizer ({α} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat) : Subgroup Gmat) ≤ 136 := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have hA : IsConj tGmat α := by
    rcases CFSG.Monster.Existence.Census.generated_group_two_involution_classes α hα with h' | h'
    · exfalso
      have hd := orderOf_dvd_card_cent h
      rw [hy, card_cent_of_conj_x h'] at hd
      revert hd
      norm_num [twoBCentralizerOrder]
    · exact h'
  have := card_inf_cent_le_gen (p := 17) (N := 68) (by norm_num) (by norm_num)
    (fun s hs => CFSG.LeanEval.Ore.B17_card_centralizer_le_all s hs) hA hy h
  omega

/-- `16 ∤ |C(y)|` for `y` of order 17 (2-part ≤ 8; `B17Bound` on a central involution of a
Sylow 2-subgroup of `C(y)`). -/
theorem cent17_not_dvd_16 (y : Gmat) (hy : orderOf y = 17) :
    ¬ 16 ∣ Nat.card (Subgroup.centralizer ({y} : Set Gmat)) := by
  intro h16
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨α, hα, hyc, h1⟩ := CFSG.LeanEval.Ore.GroupTheory.exists_involution_commute_dvd_card_inf_centralizer y h16
  have h2 : 17 ∣ Nat.card (Subgroup.centralizer ({α} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat) : Subgroup Gmat) := by
    have hyK : y ∈ (Subgroup.centralizer ({α} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat) : Subgroup Gmat) :=
      ⟨Subgroup.mem_centralizer_singleton_iff.2 hyc.symm,
      Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
    have := orderOf_dvd_natCard (⟨y, hyK⟩ : ↥(Subgroup.centralizer ({α} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat) : Subgroup Gmat))
    simpa [hy] using this
  have h3 : 272 ∣ Nat.card (Subgroup.centralizer ({α} : Set Gmat) ⊓
      Subgroup.centralizer ({y} : Set Gmat) : Subgroup Gmat) := by omega
  have := Nat.le_of_dvd Nat.card_pos h3
  have := card_inf_cent17_le hα hy hyc
  omega

end CFSG.LeanEval.Ore.M.BigPair
