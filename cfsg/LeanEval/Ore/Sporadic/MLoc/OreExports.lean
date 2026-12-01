module

public import LeanEval.Ore.Sporadic.HN
public import LeanEval.Ore.Sporadic.Th
public import LeanEval.Ore.Sporadic.He
public import CFSG.Sporadic.HN
public import CFSG.Sporadic.He
public import CFSG.Milestones.FAM_Th_simplicity
public import CFSG.RankThree.PartOne.CTP.SporadicOrders

/-!
# Ore for `HN`, `Th`, `He` in the native carriers, in the form `commutatorSet X = univ`
(from the sporadic nodes `ore_sporadic_HN/Th/He`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Blueprint

theorem nonabelian_of_card {X : Type*} [Group X] [IsSimpleGroup X] (h : ¬ (Nat.card X).Prime) :
    ¬ IsMulCommutative X := by
  intro hc
  letI : CommGroup X := { (inferInstance : Group X) with mul_comm := hc.is_comm.comm }
  exact h (IsSimpleGroup.prime_card (α := X))

theorem oreHN : commutatorSet NativeSporadic.HN = Set.univ := by
  obtain ⟨hf, -, hs⟩ := CFSG.Sporadic.HN.fam_hn_simplicity
  haveI : Finite (NativeSporadic.Carrier .HN) := hf
  haveI : IsSimpleGroup (NativeSporadic.Carrier .HN) := hs
  refine ore_sporadic_HN (nonabelian_of_card ?_)
  change ¬ Nat.Prime (Nat.card NativeSporadic.HN)
  rw [CFSG.Sporadic.HN.card_HN]; norm_num

theorem oreHe : commutatorSet NativeSporadic.He = Set.univ := by
  obtain ⟨hf, -, hs⟩ := CFSG.Sporadic.He.fam_he_simplicity
  haveI : Finite (NativeSporadic.Carrier .He) := hf
  haveI : IsSimpleGroup (NativeSporadic.Carrier .He) := hs
  refine ore_sporadic_He (nonabelian_of_card ?_)
  change ¬ Nat.Prime (Nat.card NativeSporadic.He)
  rw [CFSG.Sporadic.He.card_He]; norm_num

theorem oreTh : commutatorSet NativeSporadic.Th = Set.univ := by
  haveI : Finite (NativeSporadic.Carrier .Th) := inferInstanceAs (Finite NativeSporadic.Th)
  haveI : IsSimpleGroup (NativeSporadic.Carrier .Th) := CFSG.Milestones.fam_th_simplicity
  refine ore_sporadic_Th (nonabelian_of_card ?_)
  change ¬ Nat.Prime (Nat.card NativeSporadic.Th)
  rw [CFSG.RankThree.PartOne.CTP.card_Th]; norm_num

end CFSG.LeanEval.Ore.M
